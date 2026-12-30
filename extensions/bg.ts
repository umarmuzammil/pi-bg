/**
 * bg — background shell jobs + detachable foreground bash for pi.
 *
 * Tools:
 *   bg_run     — start a command detached, returns a job id instantly
 *   bg_status  — show a job's state + tail of its output (id accepts unique prefixes)
 *   bg_kill    — stop a job (kills the whole process tree)
 *   bg_waitjob — wait for job(s) to finish; fully interruptible with Escape
 *
 * Command:
 *   /bg        — list running jobs, inspect output, kill a job, or prune finished logs
 *
 * Extras:
 *   - The built-in `bash` tool is wrapped so a running foreground command can
 *     be promoted to a background job with Ctrl+Shift+B, or automatically
 *     after PI_BG_AUTO_MS milliseconds (default 30000, 0 disables).
 *   - Finished jobs automatically wake the agent (no polling needed).
 *   - A watchdog wakes the agent when a running job produces no output for
 *     PI_BG_IDLE_WARN_MS (default 5 minutes, 0 disables) or runs longer than
 *     PI_BG_LONG_WARN_MS (default 2 hours, 0 disables), with escalating
 *     reminders. Persistent servers are exempt when marked `persistent: true`
 *     or auto-detected.
 *   - bg_run supports `timeoutMs` (hard kill) and `idleTimeoutMs` (kill after
 *     silence). Both are enforced inside the detached runner itself, so they
 *     work even if pi exits.
 *   - Job logs are capped at PI_BG_MAX_LOG_BYTES (default 10 MB, 0 disables;
 *     the log is reset with a truncation note, keeping newest output).
 *
 * Jobs are plain files under ~/.pi/agent/bg-jobs/: <id>.log, <id>.status, jobs.json
 */

import { execFileSync, spawn, spawnSync, type ChildProcess } from "node:child_process";
import {
	closeSync,
	existsSync,
	mkdirSync,
	openSync,
	readFileSync,
	readSync,
	readdirSync,
	renameSync,
	rmSync,
	statSync,
	writeFileSync,
	writeSync,
} from "node:fs";
import { constants as osConstants } from "node:os";
import { join, resolve } from "node:path";
import {
	createBashTool,
	getAgentDir,
	getShellConfig,
	type BashOperations,
	type ExtensionAPI,
	type ExtensionUIContext,
} from "@earendil-works/pi-coding-agent";
import { Type } from "typebox";

const DIR = join(getAgentDir(), "bg-jobs");
const META = join(DIR, "jobs.json");
const LOCK_PATH = join(DIR, "jobs.lock");

const SLEEP_SLICE_MS = 500;
const MONITOR_BUSY_MS = 1000;
const MONITOR_IDLE_MS = 10_000;
const DEFAULT_WAIT_MS = 30 * 60_000;
const MAX_WAIT_MS = 24 * 60 * 60_000;
const MAX_TIMER_MS = 2_147_483_647;
const PRUNE_AGE_MS = 7 * 24 * 60 * 60 * 1000;
const MAX_FINISHED_JOBS = 200;
const BACKGROUND_SHORTCUT = "ctrl+shift+b";

const MAX_IDLE_WARNINGS = 4;
const IDLE_ESCALATION = 6; // 5m, 30m, 3h, 18h
const MAX_LONG_WARNINGS = 3;
const LONG_ESCALATION = 4; // 2h, 8h, 32h

interface Job {
	id: string;
	command: string;
	cwd: string;
	pid: number;
	startedAt: number;
	done: boolean;
	exitCode: number | null;
	finishedAt?: number;
	reason?: string;
	source?: "bg_run" | "bash";
	sessionId?: string;
	name?: string;
	persistent?: boolean;
	timeoutMs?: number;
	idleTimeoutMs?: number;
	idleWarnMs?: number;
	errorPattern?: string;
	watchErrors?: boolean;
	errorSummary?: string;
	errorDetectedAt?: number;
	errorNotifiedAt?: number;
	notified?: boolean;
	idleNotifiedAt?: number;
	idleNotifyCount?: number;
	longNotifiedAt?: number;
	longNotifyCount?: number;
}

type JobStatusKind = "running" | "finished" | "gone";

interface JobState {
	status: JobStatusKind;
	exitCode: number | null;
	reason?: string;
	finishedAt?: number;
}

interface FgHandle {
	id: string;
	command: string;
	cwd: string;
	startedAt: number;
	pid: number | null;
	isBackgroundable(): boolean;
	background(): Job | null;
}

interface ToolTextResult {
	content: { type: "text"; text: string }[];
	details: unknown;
	structuredContent?: unknown;
	isError?: boolean;
}

interface FinishedItem {
	job: Job;
	state: JobState;
}

interface StallItem {
	job: Job;
	idleMs: number;
	warningNumber: number;
	runtimeMs: number;
}

interface LongItem {
	job: Job;
	runtimeMs: number;
	warningNumber: number;
}

interface ErrorItem {
	job: Job;
	line: string;
	runtimeMs: number;
}

interface NotificationBatch {
	finished: FinishedItem[];
	stalled: StallItem[];
	longRunning: LongItem[];
	errors: ErrorItem[];
}

interface RunningView {
	job: Job;
	elapsedMs: number;
	idleMs: number;
	persistent: boolean;
	foreign: boolean;
	stalled: boolean;
	error: boolean;
	errorSummary?: string;
}

const jobsPath = (id: string) => join(DIR, `${id}.log`);
const statusPath = (id: string) => join(DIR, `${id}.status`);
const runnerPath = (id: string) => join(DIR, `${id}.runner.cjs`);
const errorPath = (id: string) => join(DIR, `${id}.err`);
const pidPath = (id: string) => join(DIR, `${id}.pid`);
const scriptPath = (id: string) => join(DIR, `${id}.sh`);

// One pi process per session: two pis attached to the same session file duplicate
// every run and fight over one console, which ends as an unresponsive input field
// with raw ANSI colour sequences flooding the terminal.
const sessionLockPath = (sessionId: string) => join(DIR, `session-${sessionId.replace(/[^a-zA-Z0-9_-]/g, "_")}.lock`);

function readLockPid(path: string): number | null {
	try {
		const pid = Number(readFileSync(path, "utf-8").trim().split(/\s+/)[0]);
		return Number.isFinite(pid) && pid > 0 ? pid : null;
	} catch {
		return null;
	}
}

function pidAlive(pid: number): boolean {
	try {
		process.kill(pid, 0);
		return true;
	} catch (err: any) {
		return err?.code === "EPERM";
	}
}

function readAutoBgMs(): number {
	const raw = process.env.PI_BG_AUTO_MS;
	if (raw === undefined || raw.trim() === "") return 30_000;
	const n = Number(raw);
	if (!Number.isFinite(n) || n < 0) return 30_000;
	return Math.min(Math.floor(n), MAX_TIMER_MS);
}

function readMsEnv(name: string, fallback: number): number {
	const raw = process.env[name];
	if (raw === undefined || raw.trim() === "") return fallback;
	const n = Number(raw);
	if (!Number.isFinite(n) || n < 0) return fallback;
	return Math.floor(n);
}

function getIdleWarnMs(): number {
	return readMsEnv("PI_BG_IDLE_WARN_MS", 5 * 60_000);
}

function getLongWarnMs(): number {
	return readMsEnv("PI_BG_LONG_WARN_MS", 2 * 60 * 60_000);
}

const DEFAULT_MAX_LOG_BYTES = 10 * 1024 * 1024;

function getMaxLogBytes(): number {
	const raw = process.env.PI_BG_MAX_LOG_BYTES;
	if (raw === undefined || raw.trim() === "") return DEFAULT_MAX_LOG_BYTES;
	const n = Number(raw);
	if (!Number.isFinite(n) || n < 0) return DEFAULT_MAX_LOG_BYTES;
	return Math.floor(n);
}

function formatBytes(bytes: number): string {
	if (bytes >= 1024 * 1024) {
		const mb = bytes / (1024 * 1024);
		return `${Number.isInteger(mb) ? mb : mb.toFixed(1)} MB`;
	}
	if (bytes >= 1024) {
		const kb = bytes / 1024;
		return `${Number.isInteger(kb) ? kb : kb.toFixed(1)} KB`;
	}
	return `${bytes} B`;
}

function makeLogTruncationNote(maxBytes: number): string {
	return `[bg] log capped at ${formatBytes(maxBytes)}; older output discarded.\n`;
}

const AUTO_BG_MS = readAutoBgMs();

function errorText(err: unknown): string {
	return err instanceof Error ? err.message : String(err);
}

function textResult(text: string, details: unknown = {}, extra: Partial<ToolTextResult> = {}): ToolTextResult {
	return { content: [{ type: "text", text }], details, ...extra };
}

function ensureDir(): void {
	try {
		mkdirSync(DIR, { recursive: true });
	} catch {
		/* ignore */
	}
}

function load(): Record<string, Job> {
	try {
		const parsed = JSON.parse(readFileSync(META, "utf-8"));
		if (parsed && typeof parsed === "object" && !Array.isArray(parsed)) {
			return parsed as Record<string, Job>;
		}
	} catch {
		/* missing or corrupt */
	}
	return {};
}

function save(jobs: Record<string, Job>): void {
	ensureDir();
	const data = JSON.stringify(jobs, null, 2);
	const tmp = `${META}.${process.pid}.${Math.random().toString(36).slice(2, 8)}.tmp`;
	try {
		writeFileSync(tmp, data);
		let renamed = false;
		for (let i = 0; i < 3 && !renamed; i++) {
			try {
				renameSync(tmp, META);
				renamed = true;
			} catch {
				/* Windows can transiently reject a rename; retry */
			}
		}
		if (!renamed) writeFileSync(META, data);
	} catch {
		try {
			writeFileSync(META, data);
		} catch {
			/* give up; job files still exist on disk */
		}
	} finally {
		try {
			if (existsSync(tmp)) rmSync(tmp, { force: true });
		} catch {
			/* ignore */
		}
	}
}

const sleepCell = new Int32Array(new SharedArrayBuffer(4));
function sleepSync(ms: number): void {
	try {
		Atomics.wait(sleepCell, 0, 0, Math.max(1, ms));
	} catch {
		/* ignore */
	}
}

/**
 * Cross-process lock around read-modify-write of jobs.json. Multiple pi
 * sessions share this file; without a lock one session's save could drop a
 * job added or finished by another. The critical sections are tiny and sync.
 */
function acquireJobsLock(): () => void {
	ensureDir();
	const started = Date.now();
	for (let attempt = 0; attempt < 500; attempt++) {
		try {
			const fd = openSync(LOCK_PATH, "wx");
			try {
				writeSync(fd, JSON.stringify({ pid: process.pid, at: Date.now() }));
			} catch {
				/* ignore */
			}
			try {
				closeSync(fd);
			} catch {
				/* ignore */
			}
			let released = false;
			return () => {
				if (released) return;
				released = true;
				try {
					rmSync(LOCK_PATH, { force: true });
				} catch {
					/* ignore */
				}
			};
		} catch (e: any) {
			if (e?.code !== "EEXIST") return () => {};
			try {
				const st = statSync(LOCK_PATH);
				if (Date.now() - st.mtimeMs > 15_000) {
					rmSync(LOCK_PATH, { force: true });
					continue;
				}
			} catch {
				continue;
			}
			if (Date.now() - started > 3000) {
				// Break a stuck lock rather than hanging a tool call forever.
				try {
					rmSync(LOCK_PATH, { force: true });
				} catch {
					/* ignore */
				}
				continue;
			}
			sleepSync(5 + Math.floor(Math.random() * 10));
		}
	}
	return () => {};
}

function mutateJobs<T>(fn: (jobs: Record<string, Job>) => { changed: boolean; value: T }): T {
	const release = acquireJobsLock();
	try {
		const jobs = load();
		const out = fn(jobs);
		if (out.changed) save(jobs);
		return out.value;
	} finally {
		release();
	}
}

function newJobId(taken?: Record<string, Job>): string {
	const alphabet = "abcdefghijklmnopqrstuvwxyz0123456789";
	const makeId = (length: number) => {
		let id = "";
		for (let i = 0; i < length; i++) id += alphabet[Math.floor(Math.random() * alphabet.length)];
		return id;
	};
	for (let attempt = 0; attempt < 50; attempt++) {
		const id = makeId(4);
		if (taken?.[id]) continue;
		if (
			existsSync(jobsPath(id)) ||
			existsSync(statusPath(id)) ||
			existsSync(runnerPath(id)) ||
			existsSync(errorPath(id)) ||
			existsSync(pidPath(id)) ||
			existsSync(scriptPath(id))
		)
			continue;
		return id;
	}
	// Practically unreachable; keep the fallback compact too.
	return makeId(5);
}

function alive(pid: number): boolean {
	if (!Number.isFinite(pid) || pid <= 0) return false;
	try {
		process.kill(pid, 0);
		return true;
	} catch (e: any) {
		return e?.code === "EPERM";
	}
}

interface StatusInfo {
	exitCode: number;
	reason?: string;
	at: number;
}

function readStatusInfo(id: string): StatusInfo | null {
	let raw: string;
	try {
		raw = readFileSync(statusPath(id), "utf-8").trim();
	} catch {
		return null;
	}
	if (!raw || raw === "__RUNNING__") return null;
	const m = raw.match(/^(-?\d+)(?:\s+([A-Za-z0-9_-]+))?$/);
	if (!m) return null;
	let at = Date.now();
	try {
		at = statSync(statusPath(id)).mtimeMs;
	} catch {
		/* ignore */
	}
	return { exitCode: parseInt(m[1], 10), reason: m[2], at };
}

function writeStatusIfRunning(path: string, exitCode: number, reason?: string): void {
	try {
		const cur = readFileSync(path, "utf-8").trim();
		if (cur && cur !== "__RUNNING__") return; // already finalized (e.g. bg_kill)
	} catch {
		/* no status yet */
	}
	try {
		writeFileSync(path, reason ? `${exitCode} ${reason}` : String(exitCode));
	} catch {
		/* ignore */
	}
}

function jobState(j: Job): JobState {
	const info = readStatusInfo(j.id);
	if (info) {
		return {
			status: "finished",
			exitCode: info.exitCode,
			reason: info.reason ?? j.reason,
			finishedAt: info.at,
		};
	}
	if (j.done) {
		if (typeof j.exitCode === "number") {
			return { status: "finished", exitCode: j.exitCode, reason: j.reason, finishedAt: j.finishedAt };
		}
		return { status: "gone", exitCode: null, reason: j.reason ?? "gone", finishedAt: j.finishedAt };
	}
	if (alive(j.pid)) return { status: "running", exitCode: null };
	return { status: "gone", exitCode: null, reason: "gone" };
}

function refreshJob(jobs: Record<string, Job>, j: Job): JobState & { changed: boolean } {
	const st = jobState(j);
	let changed = false;
	if (st.status !== "running") {
		if (!j.done) {
			j.done = true;
			changed = true;
		}
		if (st.exitCode !== null && j.exitCode !== st.exitCode) {
			j.exitCode = st.exitCode;
			changed = true;
		}
		if (st.reason && j.reason !== st.reason) {
			j.reason = st.reason;
			changed = true;
		}
		if (j.finishedAt === undefined) {
			j.finishedAt = st.finishedAt ?? Date.now();
			changed = true;
		}
	}
	if (!j.errorSummary && j.watchErrors !== false) {
		const marker = readErrorMarker(j.id);
		if (marker) {
			j.errorSummary = marker;
			j.errorDetectedAt = j.finishedAt ?? Date.now();
			changed = true;
		}
	}
	return { ...st, changed };
}

function matchJobs(jobs: Record<string, Job>, query: string): Job[] {
	const q = query.trim();
	if (!q) return [];
	if (jobs[q]) return [jobs[q]];
	return Object.values(jobs)
		.filter((j) => j.id.startsWith(q))
		.sort((a, b) => b.startedAt - a.startedAt);
}

function recentIds(jobs: Record<string, Job>, limit = 10): string {
	return Object.values(jobs)
		.sort((a, b) => b.startedAt - a.startedAt)
		.slice(0, limit)
		.map((j) => j.id)
		.join(", ");
}

function tail(path: string, bytes = 4000): string {
	try {
		const buf = readFileSync(path);
		if (buf.length <= bytes) return buf.toString("utf-8");
		let start = buf.length - bytes;
		// Do not start in the middle of a UTF-8 code point.
		while (start < buf.length && (buf[start] & 0xc0) === 0x80) start++;
		// Prefer a clean line boundary near the cut when one is available.
		const nl = buf.indexOf(0x0a, start);
		if (nl !== -1 && nl - start < 200) start = nl + 1;
		return `[…truncated…]\n` + buf.subarray(start).toString("utf-8");
	} catch {
		return "";
	}
}

function fmtDuration(ms: number): string {
	const total = Math.max(0, Math.round(ms / 1000));
	if (total < 60) return `${total}s`;
	const m = Math.floor(total / 60);
	const s = total % 60;
	if (m < 60) return s ? `${m}m ${s}s` : `${m}m`;
	const h = Math.floor(m / 60);
	const rm = m % 60;
	if (h < 24) return rm ? `${h}h ${rm}m` : `${h}h`;
	const d = Math.floor(h / 24);
	const rh = h % 24;
	return rh ? `${d}d ${rh}h` : `${d}d`;
}

function shortCommand(command: string, max = 90): string {
	const oneLine = command.replace(/\s+/g, " ").trim();
	return oneLine.length > max ? oneLine.slice(0, max - 3) + "..." : oneLine;
}

function baseName(value: string): string {
	const s = value.trim().replace(/^["']|["']$/g, "");
	const parts = s.split(/[\\/]+/).filter(Boolean);
	return parts.length ? parts[parts.length - 1] : s;
}

function tokenizeCommand(commandLine: string): string[] {
	const tokens: string[] = [];
	const re = /"([^"]*)"|'([^']*)'|`([^`]*)`|(\S+)/g;
	let m: RegExpExecArray | null;
	while ((m = re.exec(commandLine))) {
		const token = m[1] ?? m[2] ?? m[3] ?? m[4] ?? "";
		if (token) tokens.push(token);
	}
	return tokens;
}

function isEnvAssignmentToken(token: string): boolean {
	return /^[A-Za-z_][A-Za-z0-9_]*=/.test(token);
}

function urlLabel(url: string): string {
	try {
		const u = new URL(url);
		const part = u.pathname.split("/").filter(Boolean).pop();
		if (!part) return u.hostname;
		try {
			return decodeURIComponent(part);
		} catch {
			return part;
		}
	} catch {
		const part = url.split(/[\\/?#]/).filter(Boolean).pop();
		return part || url;
	}
}

function trimTitle(text: string, max: number): string {
	const one = text.replace(/\s+/g, " ").trim();
	if (one.length <= max) return one;
	return one.slice(0, Math.max(1, max - 3)) + "...";
}

/** Build a short friendly title from a command when the caller did not pass a name. */
function deriveJobTitle(command: string, max = 90): string {
	const lines = command
		.split(/\r?\n/)
		.map((l) => l.trim())
		.filter(Boolean);
	let line = "";
	for (const candidate of lines) {
		const stripped = candidate
			.replace(/^(?:[A-Za-z_][A-Za-z0-9_]*=(?:"[^"]*"|'[^']*'|\S+)\s*)+/, "")
			.trim();
		if (!stripped) continue;
		if (!/(?:&&|;|\|)/.test(stripped) && /^(?:cd|pushd|popd)\s+/i.test(stripped)) continue;
		if (/^(?:export|set|source|\.)\s+/i.test(stripped)) continue;
		line = stripped;
		break;
	}
	if (!line) line = lines[0] ?? command;
	line = line
		.replace(/^(?:cd|pushd)\s+(?:"[^"]*"|'[^']*'|[^\s&;|]+)\s*(?:&&|;)\s*/i, "")
		.trim();
	if (!line) return trimTitle(command, max);

	let tokens = tokenizeCommand(line);
	while (tokens.length && isEnvAssignmentToken(tokens[0])) tokens.shift();
	while (tokens.length && /^(?:sudo|nohup)$/i.test(tokens[0])) tokens.shift();
	if (/^env$/i.test(tokens[0] ?? "")) {
		tokens.shift();
		while (tokens.length && isEnvAssignmentToken(tokens[0])) tokens.shift();
	}
	if (/^timeout$/i.test(tokens[0] ?? "") && tokens[1] && /^\d/.test(tokens[1])) {
		tokens = tokens.slice(2);
	}
	if (/^(?:cmd|cmd\.exe)$/i.test(tokens[0] ?? "") && /^\/c$/i.test(tokens[1] ?? "")) {
		tokens = tokens.slice(2);
	}
	if (tokens.length === 0) return trimTitle(line, max);

	const exeRaw = tokens[0];
	const exe = baseName(exeRaw).replace(/\.exe$/i, "") || exeRaw;
	const exeLower = exe.toLowerCase();
	const args = tokens.slice(1);
	const joined = (parts: string[]) => trimTitle(parts.filter(Boolean).join(" "), max);

	if (/^(?:python(?:\d+(?:\.\d+)?)?|py)$/.test(exeLower)) {
		if (args[0] === "-m" && args[1]) {
			const mod = args[1];
			const rest = args.slice(2);
			if (/^(?:pip|pip3)$/i.test(mod) && /^install$/i.test(rest[0] ?? "")) {
				return joined(["pip", "install", ...rest.slice(1, 4)]);
			}
			const meaningful = rest.filter((a) => !a.startsWith("-")).slice(0, 2);
			return joined([mod, ...meaningful]);
		}
		if (args[0] && !args[0].startsWith("-")) {
			return joined([baseName(args[0]), ...args.slice(1, 3)]);
		}
		if ((args[0] === "-c" || args[0] === "-e") && args[1]) {
			return joined([`python ${args[0]}`, args[1]]);
		}
		return joined([exe, ...args.slice(0, 2)]);
	}
	if (/^(?:node|nodejs|bun|deno)$/.test(exeLower)) {
		if ((args[0] === "-e" || args[0] === "--eval") && args[1]) {
			return joined([`${exe} -e`, args[1]]);
		}
		if (args[0] && !args[0].startsWith("-")) {
			return joined([baseName(args[0]), ...args.slice(1, 3)]);
		}
		return joined([exe, ...args.slice(0, 2)]);
	}
	if (/^(?:npm|pnpm|yarn|bunx|npx|pip|pip3|uv|poetry|conda)$/.test(exeLower)) {
		if (args[0]) return joined([exe, args[0], ...args.slice(1, 3)]);
		return exe;
	}
	if (exeLower === "git" && args[0]) {
		const sub = args[0];
		const rest = args.slice(1);
		if (sub === "clone") {
			const url = rest.find(
				(a) => !a.startsWith("-") && (/^https?:\/\//i.test(a) || /^[^@\s]+@[^:\s]+:/.test(a)),
			);
			if (url) return joined(["git", "clone", urlLabel(url).replace(/\.git$/i, "")]);
		}
		if (sub === "commit") {
			const mi = rest.findIndex((a) => a === "-m" || a === "--message");
			if (mi >= 0 && rest[mi + 1]) return joined(["git", "commit", rest[mi + 1]]);
		}
		const keep = rest.filter((a) => !a.startsWith("-")).slice(0, 2);
		return joined(["git", sub, ...keep]);
	}
	if (exeLower === "curl" || exeLower === "wget" || exeLower === "yt-dlp" || exeLower === "aria2c") {
		let output = "";
		for (let i = 0; i < args.length; i++) {
			const a = args[i];
			if (
				(exeLower === "curl" && (a === "-o" || a === "--output")) ||
				(exeLower === "wget" && (a === "-O" || a === "--output-document")) ||
				((exeLower === "aria2c" || exeLower === "yt-dlp") && (a === "-o" || a === "--output"))
			) {
				output = args[i + 1] ?? "";
				i++;
			}
		}
		const url = args.find((a) => /^https?:\/\//i.test(a));
		const target = output ? baseName(output) : url ? urlLabel(url) : (args.find((a) => !a.startsWith("-")) ?? "");
		return joined([exe, target]);
	}
	if (exeLower === "ffmpeg" || exeLower === "ffprobe") {
		let input = "";
		for (let i = 0; i < args.length - 1; i++) {
			if (args[i] === "-i") input = args[i + 1] ?? "";
		}
		const output = args.length && !args[args.length - 1].startsWith("-") ? baseName(args[args.length - 1]) : "";
		const inputLabel = input ? baseName(input) : "";
		if (inputLabel && output) return joined([exe, inputLabel, "->", output]);
		return joined([exe, inputLabel || output]);
	}
	if (exeLower === "docker" || exeLower === "docker-compose") {
		if (exeLower === "docker" && args[0] === "compose" && args[1]) return joined(["docker", "compose", args[1]]);
		const sub = args[0] ?? "";
		const rest = args.slice(1).filter((a) => !a.startsWith("-"));
		return joined([exe, sub, ...rest.slice(0, 1)]);
	}
	if (/^(?:uvicorn|gunicorn|hypercorn|ollama|llama-server)$/.test(exeLower)) {
		const rest = args.filter((a) => !a.startsWith("-")).slice(0, 1);
		return joined([exe, ...rest]);
	}

	const head = args
		.filter((a) => !/^[|&;<>]/.test(a))
		.slice(0, 3)
		.map((a) => (a.includes("/") || a.includes("\\") ? baseName(a) : a));
	return joined([exe, ...head]);
}

function jobLabel(j: Job, max = 90): string {
	const name = typeof j.name === "string" ? j.name.trim() : "";
	if (name) return name.length > max ? name.slice(0, max - 3) + "..." : name;
	return deriveJobTitle(j.command, max);
}

function stateLabel(st: JobState, j: Job): string {
	if (st.status === "running") return `running (${fmtDuration(Date.now() - j.startedAt)})`;
	if (st.status === "finished") {
		const dur =
			j.finishedAt !== undefined ? `, ${fmtDuration(Math.max(0, j.finishedAt - j.startedAt))}` : "";
		const reason = st.reason && st.reason !== "exit" ? `, ${st.reason}` : "";
		return `finished (exit ${st.exitCode}${reason}${dur})`;
	}
	return "process gone (no exit status)";
}

/** Commands that are obviously long-lived servers, not finite tasks. */
function isLikelyPersistent(command: string): boolean {
	const c = command.replace(/\s+/g, " ").trim();
	if (
		/\b(?:http\.server|serve-files?|serve_static|playwright|mcp(?:-server)?|uvicorn|gunicorn|hypercorn|flask\s+run|vite|next\s+dev|nuxt\s+dev|webpack-dev-server|nodemon|ollama\s+serve|llama-server|lm-studio|docker\s+(?:compose\s+)?up|docker-compose\s+up|ngrok|cloudflared|tailscale|redis-server|mongod|tail\s+-f|npm\s+run\s+dev|yarn\s+dev|pnpm\s+dev)\b/i.test(
			c,
		)
	) {
		return true;
	}
	if (/\bpython[0-9.]*\s+[^\n]*\bserver\.py\b/i.test(c)) return true;
	if (/\bnode[0-9.]*\s+[^\n]*\bserver\.(?:m?js|cjs)\b/i.test(c)) return true;
	if (/\bpython[0-9.]*\s+-m\s+http\.server\b/i.test(c)) return true;
	return false;
}

/** Commands expected to produce no output while they are working. */
function isQuietExpected(command: string): boolean {
	const c = command.trim();
	return /^(?:sleep|timeout\s+\S+\s+sleep)\b/i.test(c);
}

// Output patterns that almost always indicate a failure, even while the process
// stays alive (e.g. a workflow/API client stuck polling after an error).
const DEFAULT_ERROR_PATTERNS: RegExp[] = [
	/\btraceback\s*\(most recent call last\)/i,
	/\b(?:modulenotfounderror|importerror|syntaxerror|typeerror|valueerror|keyerror|attributeerror|indexerror|runtimeerror|filenotfounderror|permissionerror|oserror|memoryerror|assertionerror|connectionerror|timeouterror|httperror)\b/i,
	/\b[A-Z][A-Za-z0-9_]*(?:Error|Exception)\s*:/,
	/\b(?:fatal|panic|segmentation fault|core dumped|out of memory|cuda out of memory|oom killed|killed process)\b/i,
	/\b(?:econnrefused|econnreset|etimedout|enotfound|eai_again|epipe|ehostunreach|enetunreach|socket hang up)\b/i,
	/\b(?:connection (?:refused|reset|closed|timed out)|could not connect|failed to connect|network is unreachable|name or service not known|temporary failure in name resolution)\b/i,
	/\b(?:command not found|is not recognized as an internal or external command|cannot find module|no such file or directory|permission denied|the system cannot find the path specified)\b/i,
	/\b(?:unhandledpromiserejection|uncaught exception|uncaughtexception)\b/i,
	/\b(?:execution_error|prompt_outputs_failed|prompt outputs failed|failed to validate prompt|invalid prompt|node not found|value not in list|exception_message|exception during processing)\b/i,
	/"status_str"\s*:\s*"error"/i,
	/\b(?:http(?:\/\d(?:\.\d)?)?\s*(?:error\s*)?[45]\d\d|status(?:\s*code)?\s*[:=]?\s*[45]\d\d|returned\s+(?:http\s*)?[45]\d\d)\b/i,
	/^(?:\[[^\]]*\]\s*)?(?:error|err|fatal|critical|panic)\b\s*[:\-]?/i,
	/^(?:\[[^\]]*\]\s*)?(?:failed|failure)\b\s*[:\-]?/i,
	/(?:^|[\s:])(?:error|failed|failure|exception)\s*:\s*(?!null\b|none\b|0\b|false\b)\S/i,
	/\b(?:failed to|failure:|exit code [1-9]\d*|returned non-zero|non-zero exit)\b/i,
	/!!!.*(?:exception|error)/i,
];

const NO_ERROR_MATCH = /\b(?:no|zero|0)\s+(?:errors?|failures?|exceptions?)\b|\berror[- ]free\b|\bwithout\s+(?:errors?|failures?)\b/i;
const ANSI_ESCAPE = /\x1b\[[0-9;?]*[ -/]*[@-~]/g;

function errorPatternsFor(j: Job): RegExp[] {
	const patterns = DEFAULT_ERROR_PATTERNS.slice();
	if (j.errorPattern) {
		try {
			patterns.unshift(new RegExp(j.errorPattern, "i"));
		} catch {
			/* stored pattern invalid; ignore */
		}
	}
	return patterns;
}

function readChildPid(id: string): number | undefined {
	try {
		const raw = readFileSync(pidPath(id), "utf-8").trim();
		const pid = Number(raw);
		if (Number.isFinite(pid) && pid > 0) return Math.floor(pid);
	} catch {
		/* no pid sidecar */
	}
	return undefined;
}

function readErrorMarker(id: string): string | undefined {
	try {
		const marker = readFileSync(errorPath(id), "utf-8").trim();
		if (!marker) return undefined;
		return marker.length > 300 ? marker.slice(0, 297) + "..." : marker;
	} catch {
		return undefined;
	}
}

function matchErrorLine(rawLine: string, patterns: RegExp[]): string | null {
	const line = rawLine.replace(ANSI_ESCAPE, "").replace(/\s+$/, "").trim();
	if (!line) return null;
	if (NO_ERROR_MATCH.test(line)) return null;
	for (const re of patterns) {
		if (re.test(line)) {
			return line.length > 300 ? line.slice(0, 297) + "..." : line;
		}
	}
	return null;
}

function scanJobLogForError(
	j: Job,
	offsets: Map<string, number>,
	now: number,
): { newlyDetected: boolean; line?: string } {
	if (j.watchErrors === false) return { newlyDetected: false };
	if (j.errorSummary) return { newlyDetected: false };
	// The runner records a matched error line in a sidecar file before the log
	// can be capped/rotated, so fast output bursts cannot hide a failure.
	const marker = readErrorMarker(j.id);
	if (marker) {
		void now;
		return { newlyDetected: true, line: marker };
	}
	let size = 0;
	try {
		size = statSync(jobsPath(j.id)).size;
	} catch {
		return { newlyDetected: false };
	}
	let offset = offsets.get(j.id) ?? 0;
	if (offset > size) offset = 0;
	if (size <= offset) return { newlyDetected: false };
	const MAX_SCAN = 512 * 1024;
	if (size - offset > MAX_SCAN) offset = size - MAX_SCAN;
	const len = size - offset;
	let text = "";
	try {
		const fd = openSync(jobsPath(j.id), "r");
		try {
			const buf = Buffer.alloc(len);
			const n = readSync(fd, buf, 0, len, offset);
			text = buf.subarray(0, n).toString("utf-8");
		} finally {
			closeSync(fd);
		}
	} catch {
		return { newlyDetected: false };
	}
	offsets.set(j.id, offset + len);
	if (!text) return { newlyDetected: false };
	const patterns = errorPatternsFor(j);
	for (const rawLine of text.split(/\r\n|\n|\r/)) {
		const matched = matchErrorLine(rawLine, patterns);
		if (matched) {
			void now;
			return { newlyDetected: true, line: matched };
		}
	}
	return { newlyDetected: false };
}

function isPersistentJob(j: Job): boolean {
	return j.persistent !== undefined ? j.persistent : isLikelyPersistent(j.command);
}

function looksLikeEndlessLoop(command: string): boolean {
	const c = command.replace(/\s+/g, " ").trim();
	return (
		/\bwhile\s+(?:true|:|\s*\[\s*1\s*\]|\(\(?1\)?\)?|1)\b/i.test(c) ||
		/\bwhile\s*:/i.test(c) ||
		/\bfor\s*\(\(\s*;\s*;\s*\)\)/i.test(c) ||
		/\buntil\s+(?:false|0)\b/i.test(c)
	);
}

function lastOutputAt(j: Job): number {
	try {
		return statSync(jobsPath(j.id)).mtimeMs;
	} catch {
		return j.startedAt;
	}
}

function idleMsOf(j: Job, now: number): number {
	return Math.max(0, now - lastOutputAt(j));
}

interface IdleWarningInfo {
	due: boolean;
	idleMs: number;
	warningNumber: number;
	thresholdMs: number;
	lastOutputAt: number;
}

function idleWarningInfo(j: Job, now: number): IdleWarningInfo | null {
	if (isPersistentJob(j) || isQuietExpected(j.command)) return null;
	const base = j.idleWarnMs !== undefined ? j.idleWarnMs : getIdleWarnMs();
	if (base <= 0) return null;
	const lastOut = lastOutputAt(j);
	const idleMs = Math.max(0, now - lastOut);
	let count = j.idleNotifyCount ?? 0;
	if (j.idleNotifiedAt !== undefined && lastOut > j.idleNotifiedAt) count = 0;
	if (count >= MAX_IDLE_WARNINGS) return null;
	const thresholdMs = base * Math.pow(IDLE_ESCALATION, count);
	return { due: idleMs >= thresholdMs, idleMs, warningNumber: count + 1, thresholdMs, lastOutputAt: lastOut };
}

function markIdleWarning(j: Job, now: number, info: IdleWarningInfo): void {
	j.idleNotifyCount = info.warningNumber;
	j.idleNotifiedAt = now;
}

interface LongWarningInfo {
	due: boolean;
	runtimeMs: number;
	warningNumber: number;
	thresholdMs: number;
}

function longWarningInfo(j: Job, now: number): LongWarningInfo | null {
	if (isPersistentJob(j) || isQuietExpected(j.command)) return null;
	const base = getLongWarnMs();
	if (base <= 0) return null;
	const count = j.longNotifyCount ?? 0;
	if (count >= MAX_LONG_WARNINGS) return null;
	const runtimeMs = Math.max(0, now - j.startedAt);
	const thresholdMs = base * Math.pow(LONG_ESCALATION, count);
	return { due: runtimeMs >= thresholdMs, runtimeMs, warningNumber: count + 1, thresholdMs };
}

function collectDescendants(root: number): number[] {
	try {
		const out = execFileSync("ps", ["-eo", "pid=,ppid="], { encoding: "utf-8", timeout: 2000 });
		const kids = new Map<number, number[]>();
		for (const line of out.split(/\r?\n/)) {
			const parts = line.trim().split(/\s+/);
			if (parts.length < 2) continue;
			const pid = Number(parts[0]);
			const ppid = Number(parts[1]);
			if (!Number.isFinite(pid) || !Number.isFinite(ppid)) continue;
			const arr = kids.get(ppid);
			if (arr) arr.push(pid);
			else kids.set(ppid, [pid]);
		}
		const order: number[] = [];
		const seen = new Set<number>([root]);
		const queue: number[] = [root];
		while (queue.length > 0) {
			const cur = queue.shift() as number;
			for (const child of kids.get(cur) ?? []) {
				if (seen.has(child)) continue;
				seen.add(child);
				order.push(child);
				queue.push(child);
			}
		}
		order.reverse();
		return order;
	} catch {
		return [];
	}
}

function killTreeFallbackPowerShell(rootPid: number): void {
	try {
		const systemRoot = process.env.SystemRoot || "C:\\Windows";
		const psExe = join(systemRoot, "System32", "WindowsPowerShell", "v1.0", "powershell.exe");
		const script =
			"$root=" + rootPid +
			"; $all=@(Get-CimInstance Win32_Process | Select-Object ProcessId,ParentProcessId); " +
			"$seen=@{}; $q=New-Object System.Collections.Generic.Queue[int]; $q.Enqueue($root); " +
			"while($q.Count -gt 0){ $cur=$q.Dequeue(); foreach($p in $all){ $id=[int]$p.ProcessId; " +
			"if([int]$p.ParentProcessId -eq $cur -and -not $seen.ContainsKey($id)){ $seen[$id]=$true; $q.Enqueue($id) } } }; " +
			"foreach($id in @($seen.Keys)){ Stop-Process -Id $id -Force -ErrorAction SilentlyContinue }; " +
			"Stop-Process -Id $root -Force -ErrorAction SilentlyContinue";
		spawnSync(psExe, ["-NoProfile", "-NonInteractive", "-Command", script], {
			stdio: "ignore",
			windowsHide: true,
			timeout: 8000,
		});
	} catch {
		/* ignore */
	}
}

function killTree(pid: number): void {
	if (!Number.isFinite(pid) || pid <= 0) return;
	if (process.platform === "win32") {
		let killed = false;
		try {
			const systemRoot = process.env.SystemRoot || "C:\\Windows";
			const res = spawnSync(join(systemRoot, "System32", "taskkill.exe"), ["/F", "/T", "/PID", String(pid)], {
				stdio: "ignore",
				windowsHide: true,
				timeout: 1800,
			});
			killed = res.status === 0;
			if (!killed && alive(pid)) killTreeFallbackPowerShell(pid);
		} catch {
			/* taskkill unavailable */
		}
		if (!killed && alive(pid)) {
			try {
				process.kill(pid, "SIGKILL");
			} catch {
				/* already gone */
			}
		}
	} else {
		for (const p of collectDescendants(pid)) {
			try {
				process.kill(p, "SIGKILL");
			} catch {
				/* already gone */
			}
		}
		try {
			process.kill(-pid, "SIGKILL");
		} catch {
			try {
				process.kill(pid, "SIGKILL");
			} catch {
				/* already gone */
			}
		}
	}
}

function abortableSleep(ms: number, signal?: AbortSignal): Promise<boolean> {
	if (signal?.aborted) return Promise.resolve(false);
	if (ms <= 0) return Promise.resolve(true);
	return new Promise<boolean>((resolvePromise) => {
		let settled = false;
		let timer: ReturnType<typeof setTimeout> | undefined;
		const finish = (completed: boolean) => {
			if (settled) return;
			settled = true;
			if (timer !== undefined) clearTimeout(timer);
			signal?.removeEventListener("abort", onAbort);
			resolvePromise(completed);
		};
		const onAbort = () => finish(false);
		timer = setTimeout(() => finish(true), ms);
		if (signal) {
			signal.addEventListener("abort", onAbort, { once: true });
			if (signal.aborted) finish(false);
		}
	});
}

/**
 * Wait for a child process without hanging on inherited stdio handles held
 * by detached descendants. Mirrors pi's built-in bash behavior.
 */
function waitForProcessEnd(child: ChildProcess): Promise<number | null> {
	return new Promise((resolvePromise, rejectPromise) => {
		let settled = false;
		let exited = false;
		let exitCode: number | null = null;
		let postExitTimer: ReturnType<typeof setTimeout> | undefined;
		let stdoutEnded = child.stdout === null;
		let stderrEnded = child.stderr === null;

		const cleanup = () => {
			if (postExitTimer) {
				clearTimeout(postExitTimer);
				postExitTimer = undefined;
			}
			child.removeListener("error", onError);
			child.removeListener("exit", onExit);
			child.removeListener("close", onClose);
			child.stdout?.removeListener("end", onStdoutEnd);
			child.stderr?.removeListener("end", onStderrEnd);
			child.stdout?.removeListener("data", onData);
			child.stderr?.removeListener("data", onData);
		};
		const finalize = (code: number | null) => {
			if (settled) return;
			settled = true;
			cleanup();
			child.stdout?.destroy();
			child.stderr?.destroy();
			resolvePromise(code);
		};
		const maybeFinalizeAfterExit = () => {
			if (!exited || settled) return;
			if (stdoutEnded && stderrEnded) finalize(exitCode);
		};
		const armIdleTimer = () => {
			if (postExitTimer) clearTimeout(postExitTimer);
			postExitTimer = setTimeout(() => finalize(exitCode), 100);
		};
		const onData = () => {
			if (exited && !settled) armIdleTimer();
		};
		const onStdoutEnd = () => {
			stdoutEnded = true;
			maybeFinalizeAfterExit();
		};
		const onStderrEnd = () => {
			stderrEnded = true;
			maybeFinalizeAfterExit();
		};
		const onError = (err: Error) => {
			if (settled) return;
			settled = true;
			cleanup();
			rejectPromise(err);
		};
		const onExit = (code: number | null) => {
			exited = true;
			exitCode = code;
			maybeFinalizeAfterExit();
			if (!settled) armIdleTimer();
		};
		const onClose = (code: number | null) => {
			finalize(code);
		};

		child.stdout?.once("end", onStdoutEnd);
		child.stderr?.once("end", onStderrEnd);
		child.stdout?.on("data", onData);
		child.stderr?.on("data", onData);
		child.once("error", onError);
		child.once("exit", onExit);
		child.once("close", onClose);
	});
}

function resolveShellExecutable(shell: string): string {
	if (process.platform !== "win32") return shell;
	// Git for Windows ships bin\bash.exe as a launcher that spawns the real
	// usr\bin\bash.exe. Launch the real bash directly so process-tree kills
	// have one fewer layer and cannot orphan the inner shell.
	const norm = shell.replace(/\//g, "\\");
	const m = /^(.*)\\bin\\bash\.exe$/i.exec(norm);
	if (m) {
		const candidate = join(m[1], "usr", "bin", "bash.exe");
		if (existsSync(candidate)) return candidate;
	}
	return shell;
}

function getShellCommandEnvVar(): string {
	const override = process.env.PI_BASH_COMMAND_ENV_VAR;
	if (override && override.trim()) return override.trim();
	return "PI_BASH_COMMAND";
}

/**
 * MSYS2/Cygwin bash (Git Bash, MSYS2, Cygwin) parses the Windows command line
 * it was started with before bash ever sees the command, and every run of N
 * backslashes in an argument collapses to ceil(N / 2). So `bash -c <command>`
 * silently rewrites its own input: `'\\'` arrives as `'\'`, regexes and string
 * escapes lose a backslash, heredocs are corrupted. Handing bash a script FILE
 * instead keeps the bytes intact. Unlike `bash -s`, stdin stays free, so a
 * command that itself reads stdin still works.
 */
function needsScriptFileTransport(shell: string): boolean {
	if (process.platform !== "win32") return false;
	const norm = shell.replace(/\//g, "\\").toLowerCase();
	// The legacy WSL launcher (%SystemRoot%\System32\bash.exe) is already driven over stdin.
	return !/^[a-z]:\\windows\\(system32|sysnative)\\bash\.exe$/.test(norm);
}

/** Path handed to bash as argv: forward slashes only, so MSYS has nothing to unescape. */
function bashScriptArg(path: string): string {
	return path.replace(/\\/g, "/");
}

/**
 * `cmd /c ...` is the Windows idiom models keep reaching for, but MSYS converts
 * the `/c` argument into the path `C:/`, so cmd.exe starts interactively (prints
 * its banner and exits) instead of running the command. `//c` is the MSYS
 * spelling that survives conversion. Same for `cmd /k`.
 *
 * Rewriting the command text globally would corrupt heredocs, Python/JS source
 * and quoted strings that merely contain the words `cmd /c`. Instead, every
 * script-file transport starts with small shell functions that translate only
 * the leading /c or /k switch when cmd is actually invoked. User command bytes
 * stay untouched.
 */
const WINDOWS_CMD_SHIM =
	'__pi_cmd(){ local _b="$1"; shift; local -a _a=("$@"); if [ "${#_a[@]}" -gt 0 ]; then case "${_a[0]}" in /[cCkK]) _a[0]="/${_a[0]}" ;; esac; fi; command "$_b" "${_a[@]}"; }; cmd(){ __pi_cmd cmd "$@"; }; function cmd.exe { __pi_cmd cmd.exe "$@"; }';

function windowsScriptPrelude(): string {
	if (process.platform !== "win32") return "";
	if (process.env.PI_BASH_NO_CMD_REWRITE === "1") return "";
	return WINDOWS_CMD_SHIM + "\n";
}

function prepareScriptContent(command: string): string {
	return windowsScriptPrelude() + command;
}

function buildRunnerSource(opts: {
	shell: string;
	args: string[];
	transport: "stdin" | "argv" | "env" | "file";
	scriptPath?: string;
	command: string;
	statusPath: string;
	logPath: string;
	errorPath: string;
	pidPath: string;
	maxLogBytes?: number;
	commandEnvVar?: string;
	timeoutMs?: number;
	idleTimeoutMs?: number;
	errorPattern?: string;
	watchErrors?: boolean;
}): string {
	const stdinTransport = opts.transport === "stdin";
	const envTransport = opts.transport === "env";
	const fileTransport = opts.transport === "file";
	const maxLogBytes = opts.maxLogBytes && opts.maxLogBytes > 0 ? opts.maxLogBytes : 0;
	const logTruncationNote = maxLogBytes > 0 ? makeLogTruncationNote(maxLogBytes) : "";
	const watchErrors = opts.watchErrors !== false;
	const errorPatternData: { source: string; flags: string }[] = [];
	if (watchErrors) {
		if (opts.errorPattern) {
			try {
				const custom = new RegExp(opts.errorPattern, "i");
				errorPatternData.push({ source: custom.source, flags: custom.flags });
			} catch {
				/* invalid stored pattern; ignore */
			}
		}
		for (const re of DEFAULT_ERROR_PATTERNS) errorPatternData.push({ source: re.source, flags: re.flags });
	}
	const noErrorData = { source: NO_ERROR_MATCH.source, flags: NO_ERROR_MATCH.flags };
	const ansiData = { source: ANSI_ESCAPE.source, flags: ANSI_ESCAPE.flags };
	return [
		`"use strict";`,
		`const { spawn, spawnSync } = require("node:child_process");`,
		`const fs = require("node:fs");`,
		`const path = require("node:path");`,
		`const osConstants = require("node:os").constants;`,
		`const statusPath = ${JSON.stringify(opts.statusPath)};`,
		`const logPath = ${JSON.stringify(opts.logPath)};`,
		`const errorPath = ${JSON.stringify(opts.errorPath)};`,
		`const pidPath = ${JSON.stringify(opts.pidPath)};`,
		`const maxLogBytes = ${JSON.stringify(maxLogBytes)};`,
		`const logTruncationNote = ${JSON.stringify(logTruncationNote)};`,
		`const watchErrors = ${JSON.stringify(watchErrors)};`,
		`const errorPatternData = ${JSON.stringify(errorPatternData)};`,
		`const noErrorData = ${JSON.stringify(noErrorData)};`,
		`const ansiData = ${JSON.stringify(ansiData)};`,
		`const command = ${JSON.stringify(opts.command)};`,
		`const shell = ${JSON.stringify(opts.shell)};`,
		`const baseArgs = ${JSON.stringify(opts.args)};`,
		`const stdinTransport = ${JSON.stringify(stdinTransport)};`,
		`const envTransport = ${JSON.stringify(envTransport)};`,
		`const fileTransport = ${JSON.stringify(fileTransport)};`,
		`const scriptPath = ${JSON.stringify(opts.scriptPath ? bashScriptArg(opts.scriptPath) : null)};`,
		`const scriptPrelude = ${JSON.stringify(windowsScriptPrelude())};`,
		`function cleanupScript() {`,
		`  if (fileTransport && scriptPath) { try { fs.unlinkSync(scriptPath); } catch {} }`,
		`}`,
		`process.on("exit", cleanupScript);`,
		`const commandEnvVar = ${JSON.stringify(opts.commandEnvVar ?? null)};`,
		`const timeoutMs = ${JSON.stringify(opts.timeoutMs ?? 0)};`,
		`const idleTimeoutMs = ${JSON.stringify(opts.idleTimeoutMs ?? 0)};`,
		`let finished = false;`,
		`let forcedReason = null;`,
		`let child = null;`,
		`const MAX_TIMER_MS = ${MAX_TIMER_MS};`,
		`let timeoutTimer = null;`,
		`let idleTimer = null;`,
		`let killGraceTimer = null;`,
		`const errorRes = [];`,
		`for (const p of errorPatternData) { try { errorRes.push(new RegExp(p.source, p.flags)); } catch {} }`,
		`const noErrorRe = new RegExp(noErrorData.source, noErrorData.flags);`,
		`const ansiRe = new RegExp(ansiData.source, ansiData.flags);`,
		`let errorCarry = "";`,
		`let errorDetected = false;`,
		`function writeAll(fd, chunk) {`,
		`  try {`,
		`    const buf = Buffer.isBuffer(chunk) ? chunk : Buffer.from(String(chunk));`,
		`    let offset = 0;`,
		`    while (offset < buf.length) {`,
		`      try {`,
		`        const n = fs.writeSync(fd, buf, offset, buf.length - offset);`,
		`        if (n <= 0) break;`,
		`        offset += n;`,
		`      } catch (e) {`,
		`        if (e && e.code === "EAGAIN") continue;`,
		`        break;`,
		`      }`,
		`    }`,
		`  } catch {}`,
		`}`,
		`let logFd = null;`,
		`let logBytes = 0;`,
		`function closeLogFd() {`,
		`  if (logFd !== null) { try { fs.closeSync(logFd); } catch {} logFd = null; }`,
		`}`,
		`function openFreshLog() {`,
		`  closeLogFd();`,
		`  try { logFd = fs.openSync(logPath, "w"); logBytes = 0; } catch { logFd = null; }`,
		`}`,
		`function noteErrorLine(rawLine) {`,
		`  const line = rawLine.replace(ansiRe, "").replace(/\\s+$/, "").trim();`,
		`  if (!line) return false;`,
		`  if (noErrorRe.test(line)) return false;`,
		`  for (const re of errorRes) {`,
		`    if (re.test(line)) {`,
		`      try { fs.writeFileSync(errorPath, line.length > 300 ? line.slice(0, 297) + "..." : line); } catch {}`,
		`      errorDetected = true;`,
		`      return true;`,
		`    }`,
		`  }`,
		`  return false;`,
		`}`,
		`function scanErrorChunk(chunk) {`,
		`  if (!watchErrors || errorDetected) return;`,
		`  const text = errorCarry + (Buffer.isBuffer(chunk) ? chunk.toString("utf8") : String(chunk));`,
		`  const parts = text.split(/\\r\\n|\\n|\\r/);`,
		`  errorCarry = parts.pop() || "";`,
		`  if (errorCarry.length > 4096) errorCarry = errorCarry.slice(-4096);`,
		`  for (const line of parts) {`,
		`    if (noteErrorLine(line)) return;`,
		`  }`,
		`  if (errorCarry) noteErrorLine(errorCarry);`,
		`}`,
		`function writeLogChunk(chunk) {`,
		`  if (logFd === null) return;`,
		`  const buf = Buffer.isBuffer(chunk) ? chunk : Buffer.from(String(chunk));`,
		`  if (!buf.length) return;`,
		`  if (!maxLogBytes || maxLogBytes <= 0 || logBytes + buf.length <= maxLogBytes) {`,
		`    writeAll(logFd, buf);`,
		`    logBytes += buf.length;`,
		`    return;`,
		`  }`,
		`  closeLogFd();`,
		`  try {`,
		`    logFd = fs.openSync(logPath, "w");`,
		`    logBytes = 0;`,
		`    let header = Buffer.from(logTruncationNote || "");`,
		`    if (header.length >= maxLogBytes) header = header.subarray(0, maxLogBytes);`,
		`    if (header.length) { writeAll(logFd, header); logBytes += header.length; }`,
		`    const room = maxLogBytes - logBytes;`,
		`    let tailBuf = buf;`,
		`    if (tailBuf.length > room) tailBuf = tailBuf.subarray(tailBuf.length - room);`,
		`    if (tailBuf.length) { writeAll(logFd, tailBuf); logBytes += tailBuf.length; }`,
		`  } catch { logFd = null; }`,
		`}`,
		`function writeStatus(code, reason) {`,
		`  if (finished) return;`,
		`  finished = true;`,
		`  try {`,
		`    let cur = "";`,
		`    try { cur = fs.readFileSync(statusPath, "utf8").trim(); } catch {}`,
		`    if (cur && cur !== "__RUNNING__") return;`,
		`    fs.writeFileSync(statusPath, reason ? String(code) + " " + reason : String(code));`,
		`  } catch {}`,
		`}`,
		`function killTree(pid) {`,
		`  if (!Number.isFinite(pid) || pid <= 0) return;`,
		`  if (process.platform === "win32") {`,
		`    let ok = false;`,
		`    let isAlive = false;`,
		`    try {`,
		`      const systemRoot = process.env.SystemRoot || "C:\\\\Windows";`,
		`      const res = spawnSync(path.join(systemRoot, "System32", "taskkill.exe"), ["/F", "/T", "/PID", String(pid)], { stdio: "ignore", windowsHide: true, timeout: 1800 });`,
		`      ok = res.status === 0;`,
		`      try { process.kill(pid, 0); isAlive = true; } catch {}`,
		`      if (!ok && isAlive) {`,
		`        const psExe = path.join(systemRoot, "System32", "WindowsPowerShell", "v1.0", "powershell.exe");`,
		`        const psScript = "$root=" + pid + "; $all=@(Get-CimInstance Win32_Process | Select-Object ProcessId,ParentProcessId); $seen=@{}; $q=New-Object System.Collections.Generic.Queue[int]; $q.Enqueue($root); while($q.Count -gt 0){ $cur=$q.Dequeue(); foreach($p in $all){ $id=[int]$p.ProcessId; if([int]$p.ParentProcessId -eq $cur -and -not $seen.ContainsKey($id)){ $seen[$id]=$true; $q.Enqueue($id) } } }; foreach($id in @($seen.Keys)){ Stop-Process -Id $id -Force -ErrorAction SilentlyContinue }; Stop-Process -Id $root -Force -ErrorAction SilentlyContinue";`,
		`        spawnSync(psExe, ["-NoProfile", "-NonInteractive", "-Command", psScript], { stdio: "ignore", windowsHide: true, timeout: 8000 });`,
		`      }`,
		`    } catch {}`,
		`    if (!ok) { try { process.kill(pid, "SIGKILL"); } catch {} }`,
		`    return;`,
		`  }`,
		`  try { process.kill(-pid, "SIGKILL"); } catch { try { process.kill(pid, "SIGKILL"); } catch {} }`,
		`}`,
		`function terminate(reason) {`,
		`  if (finished || forcedReason) return;`,
		`  forcedReason = reason;`,
		`  if (child && child.pid) killTree(child.pid);`,
		`  if (killGraceTimer) clearTimeout(killGraceTimer);`,
		`  killGraceTimer = setTimeout(function () {`,
		`    writeStatus(124, forcedReason || reason);`,
		`    process.exit(0);`,
		`  }, 5000);`,
		`}`,
		`function clearTimers() {`,
		`  if (timeoutTimer) { clearTimeout(timeoutTimer); timeoutTimer = null; }`,
		`  if (idleTimer) { clearTimeout(idleTimer); idleTimer = null; }`,
		`  if (killGraceTimer) { clearTimeout(killGraceTimer); killGraceTimer = null; }`,
		`}`,
		`function armIdle() {`,
		`  if (!idleTimeoutMs || idleTimeoutMs <= 0 || finished || forcedReason) return;`,
		`  if (idleTimer) clearTimeout(idleTimer);`,
		`  idleTimer = setTimeout(function () { terminate("idle-timeout"); }, Math.min(idleTimeoutMs, MAX_TIMER_MS));`,
		`}`,
		`function signalCode(signal) {`,
		`  const n = osConstants.signals && osConstants.signals[signal];`,
		`  return n ? 128 + n : 128;`,
		`}`,
		`function finalize(code, signal) {`,
		`  cleanupScript();`,
		`  if (finished) return;`,
		`  clearTimers();`,
		`  let exitCode;`,
		`  if (forcedReason) exitCode = 124;`,
		`  else if (typeof code === "number") exitCode = code;`,
		`  else if (signal) exitCode = signalCode(signal);`,
		`  else exitCode = 1;`,
		`  writeStatus(exitCode, forcedReason || undefined);`,
		`  process.exit(0);`,
		`}`,
		`openFreshLog();`,
		`let spawnEnv = process.env;`,
		`if (envTransport && commandEnvVar) {`,
		`  spawnEnv = Object.assign({}, process.env);`,
		`  spawnEnv[commandEnvVar] = command;`,
		`}`,
		`try {`,
		`  if (fileTransport && scriptPath) fs.writeFileSync(scriptPath, scriptPrelude + command, "utf-8");`,
		`  child = spawn(shell, fileTransport && scriptPath ? [scriptPath] : stdinTransport || envTransport ? baseArgs : [...baseArgs, command], {`,
		`    cwd: process.cwd(),`,
		`    env: spawnEnv,`,
		`    stdio: [stdinTransport ? "pipe" : "ignore", "pipe", "pipe"],`,
		`    windowsHide: true,`,
		`    shell: false,`,
		`    detached: process.platform !== "win32",`,
		`  });`,
		`} catch {`,
		`  cleanupScript();`,
		`  writeStatus(127, "spawn-error");`,
		`  process.exit(0);`,
		`}`,
		`try { if (child && child.pid) fs.writeFileSync(pidPath, String(child.pid)); } catch {}`,
		`if (stdinTransport) {`,
		`  child.stdin.on("error", function () {});`,
		`  child.stdin.end(command);`,
		`}`,
		`child.stdout.on("data", function (chunk) { scanErrorChunk(chunk); writeLogChunk(chunk); armIdle(); });`,
		`child.stderr.on("data", function (chunk) { scanErrorChunk(chunk); writeLogChunk(chunk); armIdle(); });`,
		`child.on("error", function () { cleanupScript(); writeStatus(127, "spawn-error"); process.exit(0); });`,
		`let exited = false;`,
		`let exitCode = null;`,
		`let exitSignal = null;`,
		`let exitGraceTimer = null;`,
		`child.on("exit", function (code, signal) {`,
		`  exited = true;`,
		`  exitCode = code;`,
		`  exitSignal = signal;`,
		`  if (exitGraceTimer) clearTimeout(exitGraceTimer);`,
		`  exitGraceTimer = setTimeout(function () {`,
		`    try { if (child.stdout) child.stdout.destroy(); } catch {}`,
		`    try { if (child.stderr) child.stderr.destroy(); } catch {}`,
		`    finalize(exitCode, exitSignal);`,
		`  }, 300);`,
		`});`,
		`child.on("close", function (code, signal) {`,
		`  if (exitGraceTimer) { clearTimeout(exitGraceTimer); exitGraceTimer = null; }`,
		`  finalize(typeof code === "number" ? code : exitCode, signal || exitSignal);`,
		`});`,
		`if (timeoutMs && timeoutMs > 0) {`,
		`  timeoutTimer = setTimeout(function () { terminate("timeout"); }, Math.min(timeoutMs, MAX_TIMER_MS));`,
		`}`,
		`armIdle();`,
		`process.on("uncaughtException", function () {`,
		`  try { if (child && child.pid) killTree(child.pid); } catch {}`,
		`  writeStatus(1, "runner-error");`,
		`  process.exit(0);`,
		`});`,
	].join("\n");
}

type SpawnJobResult = { ok: true; job: Job } | { ok: false; error: string };

async function spawnDetachedJob(opts: {
	command: string;
	cwd: string;
	shellPath?: string;
	commandPrefix?: string;
	sessionId?: string;
	source: "bg_run" | "bash";
	name?: string;
	timeoutMs?: number;
	idleTimeoutMs?: number;
	idleWarnMs?: number;
	persistent?: boolean;
	errorPattern?: string;
	watchErrors?: boolean;
}): Promise<SpawnJobResult> {
	ensureDir();
	try {
		if (!statSync(opts.cwd).isDirectory()) {
			return { ok: false, error: `Working directory is not a directory: ${opts.cwd}` };
		}
	} catch {
		return { ok: false, error: `Working directory does not exist: ${opts.cwd}` };
	}

	let shellCfg: ReturnType<typeof getShellConfig>;
	try {
		shellCfg = getShellConfig(opts.shellPath);
	} catch (err) {
		return { ok: false, error: errorText(err) };
	}

	const existing = load();
	const id = newJobId(existing);
	const log = jobsPath(id);
	const status = statusPath(id);
	const runner = runnerPath(id);
	const pidFile = pidPath(id);
	const startedAt = Date.now();
	const resolvedCommand = opts.commandPrefix ? `${opts.commandPrefix}\n${opts.command}` : opts.command;

	try {
		writeFileSync(status, "__RUNNING__");
		writeFileSync(log, "");
		const transport = (shellCfg as any).commandTransport as "stdin" | "env" | undefined;
		const useScriptFile = needsScriptFileTransport(shellCfg.shell);
		const source = buildRunnerSource({
			shell: resolveShellExecutable(shellCfg.shell),
			args: [...shellCfg.args],
			transport: useScriptFile ? "file" : transport === "stdin" || transport === "env" ? transport : "argv",
			scriptPath: useScriptFile ? scriptPath(id) : undefined,
			command: resolvedCommand,
			statusPath: status,
			logPath: log,
			errorPath: errorPath(id),
			pidPath: pidFile,
			maxLogBytes: getMaxLogBytes(),
			commandEnvVar: transport === "env" ? getShellCommandEnvVar() : undefined,
			timeoutMs: opts.timeoutMs,
			idleTimeoutMs: opts.idleTimeoutMs,
			errorPattern: opts.errorPattern,
			watchErrors: opts.watchErrors,
		});
		writeFileSync(runner, source, "utf-8");

		// The runner owns the log file and writes through a capped fd, so child
		// stdout/stderr do not need to inherit the log as stdio.
		const child = spawn(process.execPath, [runner], {
			cwd: opts.cwd,
			detached: true,
			stdio: "ignore",
			windowsHide: true,
			env: process.env,
		});

		let spawnError: Error | null = null;
		await new Promise<void>((resolveSpawn) => {
			child.once("spawn", () => resolveSpawn());
			child.once("error", (err) => {
				spawnError = err;
				resolveSpawn();
			});
		});

		if (!spawnError && (child.pid === undefined || child.pid === 0)) {
			spawnError = new Error("Background runner started without a pid");
		}
		if (spawnError) {
			for (const f of [log, status, runner, pidFile, scriptPath(id)]) {
				try {
					rmSync(f, { force: true });
				} catch {
					/* ignore */
				}
			}
			return { ok: false, error: errorText(spawnError) };
		}

		// Wait until the runner has actually spawned the shell and recorded its
		// pid (or already finished/failed). This closes the race where bg_kill
		// right after bg_run could kill the runner before its shell existed and
		// leave the command orphaned.
		const readyDeadline = Date.now() + 2000;
		while (Date.now() < readyDeadline) {
			if (existsSync(pidFile)) break;
			if (readStatusInfo(id)) break;
			if (child.pid !== undefined && !alive(child.pid)) break;
			await new Promise<void>((resolveWait) => setTimeout(resolveWait, 10));
		}

		child.unref();

		const job: Job = {
			id,
			command: opts.command,
			cwd: opts.cwd,
			pid: child.pid as number,
			startedAt,
			done: false,
			exitCode: null,
			source: opts.source,
			notified: false,
			...(opts.sessionId ? { sessionId: opts.sessionId } : {}),
			...(opts.name ? { name: opts.name } : {}),
			...(opts.persistent !== undefined ? { persistent: opts.persistent } : {}),
			...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
			...(opts.idleTimeoutMs !== undefined ? { idleTimeoutMs: opts.idleTimeoutMs } : {}),
			...(opts.idleWarnMs !== undefined ? { idleWarnMs: opts.idleWarnMs } : {}),
			...(opts.errorPattern ? { errorPattern: opts.errorPattern } : {}),
			...(opts.watchErrors !== undefined ? { watchErrors: opts.watchErrors } : {}),
		};
		mutateJobs((jobs) => {
			jobs[id] = job;
			return { changed: true, value: undefined };
		});
		return { ok: true, job };
	} catch (err) {
		for (const f of [log, status, runner, pidPath(id), scriptPath(id)]) {
			try {
				rmSync(f, { force: true });
			} catch {
				/* ignore */
			}
		}
		return { ok: false, error: errorText(err) };
	}
}

export default function (pi: ExtensionAPI) {
	ensureDir();

	// ---------------------------------------------------------------------
	// Shared runtime state
	// ---------------------------------------------------------------------
	let disposed = false;
	let monitorTimer: ReturnType<typeof setTimeout> | null = null;
	let currentSessionId: string | undefined;
	const watched = new Set<string>();
	// Jobs currently being awaited by an active bg_waitjob call. The monitor
	// still records their completion, but leaves the wake-up to that call so the
	// same turn gets the result without a duplicate follow-up turn.
	const waitSubscriptions = new Map<string, number>();
	const activeFg = new Set<FgHandle>();
	const errorScanOffsets = new Map<string, number>();

	let lastUi: ExtensionUIContext | undefined;
	let lastFooterUi: ExtensionUIContext | undefined;
	let lastFooterText: string | undefined;
	let lastWidgetUi: ExtensionUIContext | undefined;
	let lastWidgetKey: string | undefined;

	function rememberUi(ui: ExtensionUIContext | undefined): void {
		if (ui) lastUi = ui;
	}

	function watchJob(id: string, ui?: ExtensionUIContext): void {
		rememberUi(ui);
		watched.add(id);
		requestMonitorSoon();
	}

	function unwatchJob(id: string): void {
		watched.delete(id);
	}

	function stopMonitorTimer(): void {
		if (monitorTimer) {
			clearTimeout(monitorTimer);
			monitorTimer = null;
		}
	}

	function scheduleMonitor(ms: number): void {
		if (disposed) return;
		if (monitorTimer) clearTimeout(monitorTimer);
		monitorTimer = setTimeout(() => {
			monitorTimer = null;
			if (disposed) return;
			monitorTick();
		}, Math.max(20, ms));
		(monitorTimer as any).unref?.();
	}

	function requestMonitorSoon(): void {
		scheduleMonitor(50);
	}

	function isForeignJob(j: Job): boolean {
		return !!currentSessionId && !!j.sessionId && j.sessionId !== currentSessionId;
	}

	function isOwnedJob(j: Job): boolean {
		return !j.sessionId || !currentSessionId || j.sessionId === currentSessionId;
	}

	function buildRunningView(now: number): RunningView[] {
		const jobs = load();
		const out: RunningView[] = [];
		const defaultWarnBase = getIdleWarnMs();
		for (const j of Object.values(jobs)) {
			if (j.done) continue;
			const st = jobState(j);
			if (st.status !== "running") continue;
			const idleMs = idleMsOf(j, now);
			const persistent = isPersistentJob(j);
			const warnBase = j.idleWarnMs !== undefined ? j.idleWarnMs : defaultWarnBase;
			const stalled =
				!persistent && !isQuietExpected(j.command) && warnBase > 0 && idleMs >= warnBase;
			out.push({
				job: j,
				elapsedMs: Math.max(0, now - j.startedAt),
				idleMs,
				persistent,
				foreign: isForeignJob(j),
				stalled,
				error: !!j.errorSummary,
				errorSummary: j.errorSummary,
			});
		}
		out.sort((a, b) => a.job.startedAt - b.job.startedAt);
		return out;
	}

	function updateStatusUi(ui?: ExtensionUIContext): void {
		rememberUi(ui);
		const target = ui ?? lastUi;
		if (!target) return;
		let running: RunningView[];
		const now = Date.now();
		try {
			running = buildRunningView(now);
		} catch {
			return;
		}

		// Footer: compact count only; the widget above the editor has the details.
		let footerText: string | undefined;
		if (running.length > 0) {
			footerText = `bg: ${running.length}`;
		}
		try {
			if (target !== lastFooterUi || footerText !== lastFooterText) {
				target.setStatus("bg", footerText);
				lastFooterUi = target;
				lastFooterText = footerText;
			}
		} catch {
			/* UI unavailable in this mode */
		}

		// Widget: persistent list of running jobs near the editor.
		let widgetLines: string[] | undefined;
		if (running.length > 0) {
			const quietCount = running.filter((r) => r.stalled).length;
			const errorCount = running.filter((r) => r.error).length;
			const summaryBits: string[] = [];
			if (errorCount > 0) summaryBits.push(`${errorCount} error-like`);
			if (quietCount > 0) summaryBits.push(`${quietCount} quiet`);
			const lines: string[] = [];
			lines.push(
				`bg: ${running.length}${summaryBits.length ? ` (${summaryBits.join(", ")})` : ""} — /bg to manage`,
			);
			const maxShown = 2;
			for (const r of running.slice(0, maxShown)) {
				const dot = r.error ? "x" : r.stalled ? "!" : "●";
				const flags: string[] = [];
				if (r.error) flags.push("error output");
				if (r.persistent) flags.push("server");
				if (r.foreign) flags.push("other");
				if (r.stalled) flags.push(`no output ${fmtDuration(r.idleMs)}`);
				const flagText = flags.length ? ` [${flags.join(", ")}]` : "";
				lines.push(
					` ${dot} ${r.job.id} ${fmtDuration(r.elapsedMs)}${flagText} — ${jobLabel(r.job, 70)}`,
				);
			}
			if (running.length > maxShown) {
				lines.push(`   ... +${running.length - maxShown} more (use /bg)`);
			}
			widgetLines = lines;
		}
		const widgetKey = widgetLines ? widgetLines.join("\n") : "";
		try {
			if (target !== lastWidgetUi || widgetKey !== lastWidgetKey) {
				target.setWidget("bg", widgetLines, { placement: "aboveEditor" });
				lastWidgetUi = target;
				lastWidgetKey = widgetKey;
			}
		} catch {
			/* UI unavailable in this mode */
		}
	}

	function formatWakeMessage(items: FinishedItem[]): string {
		const multi = items.length > 1;
		const tailBytes = multi ? 1500 : 3000;
		const parts: string[] = [];
		parts.push(
			multi
				? `[bg] ${items.length} background jobs finished:`
				: `[bg] Background job ${items[0].job.id} finished:`,
		);
		items.forEach(({ job, state }, idx) => {
			const prefix = multi ? `${idx + 1}. ` : "";
			let status: string;
			if (state.status === "finished") {
				const elapsed = fmtDuration(Math.max(0, (job.finishedAt ?? Date.now()) - job.startedAt));
				const reason = state.reason && state.reason !== "exit" ? `, ${state.reason}` : "";
				status = `finished (exit ${state.exitCode}${reason}) in ${elapsed}`;
			} else {
				status = `process exited without recording an exit code${state.reason ? ` (${state.reason})` : ""}`;
			}
			parts.push(`${prefix}Job ${job.id} (${jobLabel(job, 80)}) ${status}`);
			if (job.errorSummary) parts.push(`error-like output detected: ${job.errorSummary}`);
			if (job.name) parts.push(`command: ${shortCommand(job.command, 200)}`);
			parts.push(`cwd: ${job.cwd}`);
			parts.push(`--- output tail ---\n${tail(jobsPath(job.id), tailBytes) || "(no output)"}`);
		});
		parts.push(
			multi
				? "Use bg_status id=<id> for full output, or continue with your task."
				: `Use bg_status id=${items[0].job.id} for full output, or continue with your task.`,
		);
		return parts.join("\n");
	}

	function formatStallSection(items: StallItem[]): string {
		const parts: string[] = [];
		parts.push(
			items.length > 1
				? `[bg] STALL WARNING: ${items.length} running jobs have produced no output:`
				: `[bg] STALL WARNING: background job ${items[0].job.id} has produced no output:`,
		);
		items.forEach((item, idx) => {
			const { job, idleMs, runtimeMs, warningNumber } = item;
			const prefix = items.length > 1 ? `${idx + 1}. ` : "";
			parts.push(
				`${prefix}Job ${job.id} (${jobLabel(job, 80)}) — no output for ${fmtDuration(idleMs)} (running ${fmtDuration(runtimeMs)}, pid ${job.pid}, warning ${warningNumber}/${MAX_IDLE_WARNINGS})`,
			);
			if (job.name) parts.push(`command: ${shortCommand(job.command, 180)}`);
			parts.push(`cwd: ${job.cwd}`);
			parts.push(
				`It may be hung, waiting on a dead network connection/input, or silently waiting. It will not finish on its own if it is stuck.`,
			);
			parts.push(
				`Inspect: bg_status id=${job.id} · Stop: bg_kill id=${job.id} · If this is a legitimate persistent server, restart it with persistent:true to silence warnings.`,
			);
			parts.push(`--- output tail ---\n${tail(jobsPath(job.id), 1500) || "(no output)"}`);
		});
		return parts.join("\n");
	}

	function formatLongSection(items: LongItem[]): string {
		const parts: string[] = [];
		parts.push(
			items.length > 1
				? `[bg] LONG-RUNNING WARNING: ${items.length} background jobs have been running for a long time:`
				: `[bg] LONG-RUNNING WARNING: background job ${items[0].job.id} has been running for a long time:`,
		);
		items.forEach((item, idx) => {
			const { job, runtimeMs, warningNumber } = item;
			const prefix = items.length > 1 ? `${idx + 1}. ` : "";
			parts.push(
				`${prefix}Job ${job.id} (${jobLabel(job, 80)}) — running for ${fmtDuration(runtimeMs)} (pid ${job.pid}, warning ${warningNumber}/${MAX_LONG_WARNINGS})`,
			);
			if (job.name) parts.push(`command: ${shortCommand(job.command, 180)}`);
			parts.push(`cwd: ${job.cwd}`);
			parts.push(
				`If this is a timer/waiter loop that is meant to wake you later, it will never finish: stop it and use a one-shot sleep command or set timeoutMs on bg_run.`,
			);
			parts.push(`Inspect: bg_status id=${job.id} · Stop: bg_kill id=${job.id}`);
		});
		return parts.join("\n");
	}

	function formatErrorSection(items: ErrorItem[]): string {
		const parts: string[] = [];
		parts.push(
			items.length > 1
				? `[bg] POSSIBLE FAILURE: ${items.length} running jobs printed error-like output (still running):`
				: `[bg] POSSIBLE FAILURE: background job ${items[0].job.id} printed error-like output (still running):`,
		);
		items.forEach((item, idx) => {
			const { job, line, runtimeMs } = item;
			const prefix = items.length > 1 ? `${idx + 1}. ` : "";
			parts.push(`${prefix}Job ${job.id} (${jobLabel(job, 80)}) — running ${fmtDuration(runtimeMs)} (pid ${job.pid})`);
			parts.push(`matched output: ${line}`);
			parts.push(`command: ${shortCommand(job.command, 180)}`);
			parts.push(`cwd: ${job.cwd}`);
			parts.push(
				`It has NOT exited, so it may be stuck waiting after failing. Inspect: bg_status id=${job.id} · Stop: bg_kill id=${job.id}`,
			);
			parts.push(`--- output tail ---\n${tail(jobsPath(job.id), 1800) || "(no output)"}`);
		});
		return parts.join("\n");
	}

	function buildBatchMessage(batch: NotificationBatch): string {
		const parts: string[] = [];
		if (batch.finished.length > 0) parts.push(formatWakeMessage(batch.finished));
		if (batch.errors.length > 0) parts.push(formatErrorSection(batch.errors));
		if (batch.stalled.length > 0) parts.push(formatStallSection(batch.stalled));
		if (batch.longRunning.length > 0) parts.push(formatLongSection(batch.longRunning));
		return parts.join("\n\n");
	}

	function sendNotificationBatch(batch: NotificationBatch): void {
		if (
			batch.finished.length === 0 &&
			batch.stalled.length === 0 &&
			batch.longRunning.length === 0 &&
			batch.errors.length === 0
		) {
			return;
		}
		const content = buildBatchMessage(batch);
		const details = {
			jobId:
				batch.finished[0]?.job.id ??
				batch.errors[0]?.job.id ??
				batch.stalled[0]?.job.id ??
				batch.longRunning[0]?.job.id,
			exitCode: batch.finished[0]?.state.exitCode ?? null,
			jobIds: [
				...batch.finished.map((f) => f.job.id),
				...batch.errors.map((e) => e.job.id),
				...batch.stalled.map((s) => s.job.id),
				...batch.longRunning.map((l) => l.job.id),
			],
			finished: batch.finished.map((f) => ({
				jobId: f.job.id,
				exitCode: f.state.exitCode,
				status: f.state.status,
				reason: f.state.reason,
			})),
			errors: batch.errors.map((e) => ({ jobId: e.job.id, line: e.line })),
			stalled: batch.stalled.map((s) => ({
				jobId: s.job.id,
				idleMs: s.idleMs,
				warningNumber: s.warningNumber,
			})),
			longRunning: batch.longRunning.map((l) => ({
				jobId: l.job.id,
				runtimeMs: l.runtimeMs,
				warningNumber: l.warningNumber,
			})),
		};
		try {
			const sent = pi.sendMessage(
				{
					customType: "bg-job",
					content,
					display: true,
					details,
				},
				// steer delivers at the next tool/turn boundary while the agent is busy;
				// followUp waits until the whole agent run ends, which shows up as a
				// stale notification after the agent has already answered.
				{ triggerTurn: true, deliverAs: "steer" },
			);
			// pi 1.8 returns a Promise; ignore async failures from a reload/shutdown.
			if (sent && typeof (sent as any).catch === "function") (sent as any).catch(() => {});
		} catch {
			/* runtime went away (reload/shutdown) */
		}
	}

	function monitorTick(): void {
		if (disposed) return;
		let nextDelay = MONITOR_IDLE_MS;
		try {
			const now = Date.now();
			const sid = currentSessionId;
			const result = mutateJobs((jobs) => {
				let changed = false;
				const finished: FinishedItem[] = [];
				const stalled: StallItem[] = [];
				const longRunning: LongItem[] = [];
				const errors: ErrorItem[] = [];

				const candidateIds = new Set<string>([...watched, ...waitSubscriptions.keys()]);
				for (const [id, j] of Object.entries(jobs)) {
					if (!j.done) candidateIds.add(id);
				}

				for (const id of candidateIds) {
					const j = jobs[id];
					if (!j) {
						watched.delete(id);
						errorScanOffsets.delete(id);
						continue;
					}
					const st = refreshJob(jobs, j);
					if (st.changed) changed = true;
					if (st.status === "running") {
						if (sid && j.sessionId === sid && !watched.has(id)) watched.add(id);

						// Scan newly appended output for error-like lines even if the
						// process stays alive (the ComfyUI/hung-client failure mode).
						const scan = scanJobLogForError(j, errorScanOffsets, now);
						if (scan.newlyDetected && scan.line) {
							j.errorSummary = scan.line;
							j.errorDetectedAt = now;
							changed = true;
						}

						if (!watched.has(id)) continue;
						const subscribed = (waitSubscriptions.get(id) ?? 0) > 0;
						const runningFor = Math.max(0, now - j.startedAt);

						if (subscribed) {
							// bg_waitjob owns warning/completion delivery while it waits.
							continue;
						}

						if (j.errorSummary && j.errorNotifiedAt === undefined) {
							j.errorNotifiedAt = now;
							changed = true;
							errors.push({ job: { ...j }, line: j.errorSummary, runtimeMs: runningFor });
						}
						const idleInfo = idleWarningInfo(j, now);
						if (idleInfo && idleInfo.due) {
							markIdleWarning(j, now, idleInfo);
							changed = true;
							stalled.push({
								job: { ...j },
								idleMs: idleInfo.idleMs,
								warningNumber: idleInfo.warningNumber,
								runtimeMs: runningFor,
							});
						}
						const longInfo = longWarningInfo(j, now);
						if (longInfo && longInfo.due) {
							j.longNotifyCount = longInfo.warningNumber;
							j.longNotifiedAt = now;
							changed = true;
							longRunning.push({
								job: { ...j },
								runtimeMs: longInfo.runtimeMs,
								warningNumber: longInfo.warningNumber,
							});
						}
					} else if (watched.has(id)) {
						watched.delete(id);
						errorScanOffsets.delete(id);
						if ((waitSubscriptions.get(id) ?? 0) > 0) {
							// bg_waitjob owns the wake-up for this job.
							continue;
						}
						finished.push({
							job: { ...j },
							state: {
								status: st.status,
								exitCode: st.exitCode,
								reason: st.reason,
								finishedAt: j.finishedAt,
							},
						});
						if (isOwnedJob(j) && j.notified !== true) {
							j.notified = true;
							changed = true;
						}
					}
				}

				return { changed, value: { finished, stalled, longRunning, errors } };
			});

			const running = buildRunningView(Date.now());
			updateStatusUi();
			nextDelay = running.length > 0 || watched.size > 0 || waitSubscriptions.size > 0 ? MONITOR_BUSY_MS : MONITOR_IDLE_MS;
			if (
				result.finished.length > 0 ||
				result.stalled.length > 0 ||
				result.longRunning.length > 0 ||
				result.errors.length > 0
			) {
				sendNotificationBatch(result);
			}
		} catch {
			nextDelay = 5000;
		}
		scheduleMonitor(nextDelay);
	}

	function pruneJobs(): void {
		const cutoff = Date.now() - PRUNE_AGE_MS;
		mutateJobs((jobs) => {
			let changed = false;
			const removeFiles = (id: string) => {
				for (const f of [jobsPath(id), statusPath(id), runnerPath(id), errorPath(id), pidPath(id), scriptPath(id)]) {
					try {
						rmSync(f, { force: true });
					} catch {
						/* ignore */
					}
				}
			};

			// Drop old finished jobs and their files.
			for (const [id, j] of Object.entries(jobs)) {
				if (jobState(j).status === "running") continue;
				const when = j.finishedAt ?? j.startedAt ?? 0;
				if (when < cutoff) {
					delete jobs[id];
					changed = true;
					removeFiles(id);
				}
			}

			// Bound the number of finished job records we keep around.
			const finished = Object.values(jobs)
				.filter((j) => jobState(j).status !== "running")
				.sort((a, b) => b.startedAt - a.startedAt);
			for (const j of finished.slice(MAX_FINISHED_JOBS)) {
				delete jobs[j.id];
				changed = true;
				removeFiles(j.id);
			}

			// Remove orphaned files (e.g. from a crash before jobs.json was saved).
			try {
				for (const f of readdirSync(DIR)) {
					const full = join(DIR, f);
					if (f === "jobs.lock" || f.startsWith("jobs.json")) continue;
					const id = f.split(".")[0];
					if (jobs[id]) continue;
					try {
						if (statSync(full).mtimeMs < cutoff) rmSync(full, { force: true });
					} catch {
						/* ignore */
					}
				}
			} catch {
				/* ignore */
			}

			return { changed, value: undefined };
		});
	}

	function getSettingsSafe(): Record<string, any> {
		try {
			return (pi.getSettings() as any) ?? {};
		} catch {
			return {};
		}
	}

	function getSessionIdSafe(ctx: any): string | undefined {
		try {
			return typeof ctx?.sessionManager?.getSessionId === "function"
				? ctx.sessionManager.getSessionId()
				: undefined;
		} catch {
			return undefined;
		}
	}

	function jobDetailLines(j: Job, st: JobState, now: number): string[] {
		const lines: string[] = [];
		lines.push(`Job ${j.id}${j.name ? ` — ${j.name}` : ""}`);
		lines.push(`status: ${stateLabel(st, j)}`);
		if (st.status === "running") {
			const idle = idleMsOf(j, now);
			lines.push(`runtime: ${fmtDuration(Math.max(0, now - j.startedAt))}`);
			lines.push(`last output: ${fmtDuration(idle)} ago`);
			const persistent = isPersistentJob(j);
			if (persistent) {
				lines.push(`persistent: yes (server / long-lived; stall warnings suppressed)`);
			} else if (isQuietExpected(j.command)) {
				lines.push(`note: this command is expected to be quiet`);
			} else {
				const warnMs = j.idleWarnMs !== undefined ? j.idleWarnMs : getIdleWarnMs();
				if (warnMs > 0 && idle >= warnMs) {
					lines.push(`WARNING: no output for ${fmtDuration(idle)} - job may be stalled/hung`);
				} else if (warnMs > 0) {
					lines.push(`stall warning after: ${fmtDuration(Math.max(0, warnMs - idle))} more silence`);
				}
			}
		} else if (j.finishedAt !== undefined) {
			lines.push(
				`finished: ${new Date(j.finishedAt).toISOString()} (${fmtDuration(Math.max(0, j.finishedAt - j.startedAt))} runtime)`,
			);
		}
		if (st.reason) lines.push(`reason: ${st.reason}`);
		if (j.errorSummary) {
			lines.push(`ERROR-LIKE OUTPUT DETECTED: ${j.errorSummary}`);
			lines.push(`error notified: ${j.errorNotifiedAt ? new Date(j.errorNotifiedAt).toISOString() : "no"}`);
		}
		lines.push(`command: ${j.command}`);
		lines.push(`cwd: ${j.cwd}`);
		lines.push(`pid: ${j.pid}`);
		lines.push(`started: ${new Date(j.startedAt).toISOString()}`);
		if (j.source) lines.push(`source: ${j.source}`);
		const session =
			!j.sessionId
				? "unknown"
				: currentSessionId && j.sessionId === currentSessionId
					? "current session"
					: `other session ${j.sessionId}`;
		lines.push(`session: ${session}`);
		if (j.timeoutMs) lines.push(`timeoutMs: ${j.timeoutMs}`);
		if (j.idleTimeoutMs) lines.push(`idleTimeoutMs: ${j.idleTimeoutMs}`);
		if (j.idleWarnMs !== undefined) lines.push(`idleWarnMs: ${j.idleWarnMs}`);
		if (j.errorPattern) lines.push(`errorPattern: ${j.errorPattern}`);
		if (j.watchErrors === false) lines.push(`error watching: disabled`);
		if (isPersistentJob(j)) lines.push(`persistent: yes`);
		lines.push(`log: ${jobsPath(j.id)}`);
		return lines;
	}

	function oneLineJob(j: Job, st: JobState, now: number): string {
		const flags: string[] = [];
		if (st.status === "running") {
			flags.push(`running ${fmtDuration(Math.max(0, now - j.startedAt))}`);
			if (j.errorSummary) flags.push("error output");
			if (isPersistentJob(j)) flags.push("server");
			else {
				const idle = idleMsOf(j, now);
				const warnMs = j.idleWarnMs !== undefined ? j.idleWarnMs : getIdleWarnMs();
				if (!isQuietExpected(j.command) && warnMs > 0 && idle >= warnMs) {
					flags.push(`quiet ${fmtDuration(idle)}`);
				} else if (idle >= 60_000) {
					flags.push(`idle ${fmtDuration(idle)}`);
				}
			}
		} else {
			flags.push(stateLabel(st, j));
		}
		if (isForeignJob(j)) flags.push("other session");
		const suffix = isForeignJob(j) && j.sessionId ? ` (session ${j.sessionId.slice(0, 8)})` : "";
		const label = j.name ? `${j.name} — ${shortCommand(j.command, 60)}` : shortCommand(j.command, 85);
		return `[${flags.join(", ")}] ${j.id} — ${label}${suffix}`;
	}

	function jobSummaryText(rawId: string): { text: string; job?: Job; error?: boolean } {
		const initial = load();
		const matches = matchJobs(initial, rawId);
		if (matches.length === 0) {
			return { text: `Unknown job: ${rawId}. Known jobs: ${recentIds(initial) || "(none)"}`, error: true };
		}
		if (matches.length > 1) {
			return { text: `Job id "${rawId}" is ambiguous: ${matches.map((m) => m.id).join(", ")}`, error: true };
		}
		const jobId = matches[0].id;
		return mutateJobs((jobs) => {
			const j = jobs[jobId];
			if (!j) return { changed: false, value: { text: `Unknown job: ${rawId}`, error: true } };
			const st = refreshJob(jobs, j);
			let changed = st.changed;
			if (st.status !== "running" && isOwnedJob(j) && j.notified !== true) {
				j.notified = true;
				changed = true;
			}
			unwatchJob(j.id);
			const now = Date.now();
			const lines = jobDetailLines(j, st, now);
			lines.push(`--- output tail ---`);
			lines.push(tail(jobsPath(j.id), 12000) || "(no output)");
			return { changed, value: { text: lines.join("\n"), job: { ...j } } };
		});
	}

	function killJob(rawId: string): { text: string; details: Record<string, unknown>; error?: boolean } {
		if (!rawId) return { text: "Error: id is required.", details: { error: true }, error: true };
		const initial = load();
		const matches = matchJobs(initial, rawId);
		if (matches.length === 0) {
			return {
				text: `Unknown job: ${rawId}. Known jobs: ${recentIds(initial) || "(none)"}`,
				details: { error: true },
				error: true,
			};
		}
		if (matches.length > 1) {
			return {
				text: `Job id "${rawId}" is ambiguous: ${matches.map((m) => m.id).join(", ")}`,
				details: { error: true },
				error: true,
			};
		}
		const jobId = matches[0].id;
		return mutateJobs((jobs) => {
			const j = jobs[jobId];
			if (!j) {
				return { changed: false, value: { text: `Unknown job: ${rawId}.`, details: { error: true }, error: true } };
			}
			const st = refreshJob(jobs, j);
			let changed = st.changed;
			if (st.status !== "running") {
				unwatchJob(j.id);
				return {
					changed,
					value: {
						text: `Job ${j.id} is not running (${stateLabel(st, j)}).`,
						details: { jobId: j.id },
					},
				};
			}

			const childPid = readChildPid(j.id);
			if (childPid && childPid !== j.pid) killTree(childPid);
			if (alive(j.pid)) killTree(j.pid);
			try {
				writeFileSync(statusPath(j.id), "-1 killed");
			} catch {
				/* ignore */
			}
			// The runner is force-killed, so it cannot clean up its own script file.
			try {
				rmSync(scriptPath(j.id), { force: true });
			} catch {
				/* ignore */
			}
			j.done = true;
			j.exitCode = -1;
			j.reason = "killed";
			j.finishedAt = Date.now();
			if (isOwnedJob(j)) j.notified = true;
			unwatchJob(j.id);
			changed = true;
			return {
				changed,
				value: {
					text: `Killed job ${j.id} (${jobLabel(j, 80)}, pid ${j.pid})`,
					details: { jobId: j.id },
				},
			};
		});
	}

	// ---------------------------------------------------------------------
	// bg_run
	// ---------------------------------------------------------------------
	pi.registerTool({
		name: "bg_run",
		label: "bg_run",
		description:
			"Start a long-running shell command in the background (detached). Returns a job id immediately; the command keeps running and the agent is automatically invoked with its output tail when it finishes, prints error-like output, stalls with no output, or runs unusually long. " +
			"Use this for builds, installs, downloads, test suites, training, servers, or anything likely to take longer than ~30 seconds. For quick commands (<~30s) use the normal bash tool directly. " +
			"Always pass name (a short title like 'download model' or 'comfy workflow'). Optional: timeoutMs (hard auto-kill limit), idleTimeoutMs (auto-kill after this much silence), idleWarnMs (per-job silence warning threshold), errorPattern (extra regex for failure output), watchErrors:false (disable error scanning), persistent (set true for servers you intend to leave running).",
		promptSnippet: "Start a long-running shell command in the background (give it a name; auto-wakes on finish/error/stall/timeout)",
		promptGuidelines: [
			"Use the normal bash tool directly for quick commands expected to finish within ~30 seconds; use bg_run for builds, installs, downloads, tests, training, servers, or anything likely to take longer.",
			"Always pass a short descriptive name to bg_run (e.g. 'download model', 'comfy workflow', 'build frontend'). This title is shown in the widget, status output, and notifications instead of only the raw command.",
			"After bg_run, end your turn instead of polling — you will be automatically woken with the output when the job finishes, prints error-like output, stalls, or timeouts. Use bg_waitjob only when you need the result in the same turn.",
			"Pass timeoutMs for any job you cannot trust to terminate on its own (downloads, ComfyUI/queue workflows, retries, watchers). Pass idleTimeoutMs if it should be killed after silence, and a short idleWarnMs (e.g. 20000) for workflows that fail quickly but might then hang.",
			"bg_run scans output for common failure lines and wakes you immediately even if the process stays alive. If a tool has a specific failure message, pass it as errorPattern; set watchErrors:false only for noisy logs that print harmless error words.",
			"Never simulate a timer or periodic wake-up with an endless background loop: use a one-shot `sleep N` command so bg_run finishes and wakes you, or set timeoutMs.",
			"Set persistent:true for servers (dev servers, MCP/Playwright servers, file servers) that should keep running; they show in the bg widget and are exempt from stall warnings. Kill them with bg_kill when done.",
			"If a job is quiet/stalled or shows error-like output, the watchdog wakes you: inspect with bg_status, then either continue waiting or bg_kill it.",
		],
		parameters: Type.Object({
			command: Type.String({ description: "Shell command to run in the background" }),
			name: Type.Optional(Type.String({ description: "Short human-readable title shown in the UI and notifications (e.g. 'download model', 'comfy workflow')." })),
			cwd: Type.Optional(Type.String({ description: "Working directory (default: session cwd)" })),
			timeoutMs: Type.Optional(
				Type.Number({ description: "Hard runtime limit in milliseconds; the process tree is killed and reported as timeout (enforced even if pi exits)." }),
			),
			idleTimeoutMs: Type.Optional(
				Type.Number({ description: "Kill the job if it produces no output for this many milliseconds (enforced even if pi exits)." }),
			),
			idleWarnMs: Type.Optional(
				Type.Number({ description: "Per-job silence threshold for the stall warning (ms); overrides PI_BG_IDLE_WARN_MS. Use 0 to disable for this job." }),
			),
			errorPattern: Type.Optional(
				Type.String({ description: "Extra case-insensitive regex for failure lines in output; combined with built-in failure detection." }),
			),
			watchErrors: Type.Optional(
				Type.Boolean({ description: "Set false to disable error-like output detection for this job (default true)." }),
			),
			persistent: Type.Optional(
				Type.Boolean({ description: "True for long-lived servers: suppresses stall/idle warnings and marks the job as a server in the UI." }),
			),
		}),
		async execute(_id, params, _signal, _onUpdate, ctx) {
			const p = (params ?? {}) as {
				command?: string;
				name?: string;
				cwd?: string;
				timeoutMs?: number;
				idleTimeoutMs?: number;
				idleWarnMs?: number;
				errorPattern?: string;
				watchErrors?: boolean;
				persistent?: boolean;
			};
			const command = String(p.command ?? "");
			if (!command.trim()) {
				return textResult("Error: command is required.", { error: true });
			}
			const rawName = typeof p.name === "string" ? p.name.trim() : "";
			const name = rawName ? (rawName.length > 120 ? rawName.slice(0, 117) + "..." : rawName) : undefined;
			let timeoutMs: number | undefined;
			if (p.timeoutMs !== undefined) {
				if (typeof p.timeoutMs !== "number" || !Number.isFinite(p.timeoutMs) || p.timeoutMs <= 0) {
					return textResult("Error: timeoutMs must be a positive number of milliseconds.", { error: true });
				}
				timeoutMs = Math.floor(p.timeoutMs);
				if (timeoutMs > MAX_TIMER_MS) {
					return textResult(`Error: timeoutMs is too large (maximum ${MAX_TIMER_MS} ms).`, { error: true });
				}
			}
			let idleTimeoutMs: number | undefined;
			if (p.idleTimeoutMs !== undefined) {
				if (typeof p.idleTimeoutMs !== "number" || !Number.isFinite(p.idleTimeoutMs) || p.idleTimeoutMs <= 0) {
					return textResult("Error: idleTimeoutMs must be a positive number of milliseconds.", { error: true });
				}
				idleTimeoutMs = Math.floor(p.idleTimeoutMs);
				if (idleTimeoutMs > MAX_TIMER_MS) {
					return textResult(`Error: idleTimeoutMs is too large (maximum ${MAX_TIMER_MS} ms).`, { error: true });
				}
			}
			let idleWarnMs: number | undefined;
			if (p.idleWarnMs !== undefined) {
				if (typeof p.idleWarnMs !== "number" || !Number.isFinite(p.idleWarnMs) || p.idleWarnMs < 0) {
					return textResult("Error: idleWarnMs must be a non-negative number of milliseconds.", { error: true });
				}
				idleWarnMs = Math.floor(p.idleWarnMs);
			}
			let errorPattern: string | undefined;
			if (p.errorPattern !== undefined) {
				const pat = String(p.errorPattern).trim();
				if (pat) {
					try {
						new RegExp(pat, "i");
					} catch (err) {
						return textResult(`Error: invalid errorPattern regex: ${errorText(err)}`, { error: true });
					}
					errorPattern = pat;
				}
			}
			const watchErrors = typeof p.watchErrors === "boolean" ? p.watchErrors : undefined;
			const persistent = typeof p.persistent === "boolean" ? p.persistent : undefined;

			const settings = getSettingsSafe();
			const baseCwd = ctx?.cwd ?? process.cwd();
			const rawCwd = p.cwd !== undefined && String(p.cwd).trim() !== "" ? String(p.cwd) : baseCwd;
			const cwd = resolve(baseCwd, rawCwd);
			const res = await spawnDetachedJob({
				command,
				cwd,
				shellPath: settings.shellPath,
				commandPrefix: settings.shellCommandPrefix,
				sessionId: getSessionIdSafe(ctx),
				source: "bg_run",
				name,
				timeoutMs,
				idleTimeoutMs,
				idleWarnMs,
				errorPattern,
				watchErrors,
				persistent,
			});
			if (!res.ok) {
				updateStatusUi(ctx?.ui);
				return textResult(`Failed to start background job: ${res.error}`, { error: true });
			}
			const job = res.job;
			watchJob(job.id, ctx?.ui);
			updateStatusUi(ctx?.ui);
			requestMonitorSoon();
			const flags: string[] = [];
			if (timeoutMs) flags.push(`timeout ${fmtDuration(timeoutMs)} (auto-kill)`);
			if (idleTimeoutMs) flags.push(`idle timeout ${fmtDuration(idleTimeoutMs)} (auto-kill)`);
			if (idleWarnMs !== undefined) flags.push(idleWarnMs > 0 ? `stall warning ${fmtDuration(idleWarnMs)}` : "stall warning off");
			if (isPersistentJob(job)) flags.push("persistent/server (stall warnings off)");
			if (errorPattern) flags.push(`errorPattern /${errorPattern}/i`);
			if (watchErrors === false) flags.push("error scanning off");
			let extra = flags.length > 0 ? `Options: ${flags.join(" · ")}.\n` : "";
			if (looksLikeEndlessLoop(command) && !timeoutMs) {
				extra +=
					"Warning: this command looks like an endless loop/waiter. If it is meant as a timer, use a one-shot `sleep` or set timeoutMs; otherwise it may run forever.\n";
			}
			const startTitle = name || deriveJobTitle(command, 80);
			return textResult(
				`Started background job ${job.id}${startTitle ? ` (${startTitle})` : ""} (pid ${job.pid}).\n` +
					`It runs detached. You will be woken automatically when it finishes, prints error-like output, stalls with no output, or runs unusually long (no polling needed).\n` +
					extra +
					`Check progress: bg_status id=${job.id} · stop: bg_kill id=${job.id}\n` +
					`Log file: ${jobsPath(job.id)}`,
				{ jobId: job.id, name, pid: job.pid, timeoutMs, idleTimeoutMs, idleWarnMs, errorPattern, persistent: isPersistentJob(job) },
			);
		},
	});

	// ---------------------------------------------------------------------
	// bg_status
	// ---------------------------------------------------------------------
	pi.registerTool({
		name: "bg_status",
		label: "bg_status",
		description:
			"Show the state (running / finished with exit code / process gone), runtime, idle time, session, and output tail of background jobs. Omit id to list jobs (running first); pass an id or unique prefix to inspect one in detail.",
		promptSnippet: "Check background job status and output tail",
		promptGuidelines: [],
		parameters: Type.Object({
			id: Type.Optional(Type.String({ description: "Job id or unique prefix. Omit to list recent jobs." })),
		}),
		async execute(_id, params, _signal, _onUpdate, ctx) {
			const p = (params ?? {}) as { id?: string };
			const rawId = typeof p.id === "string" ? p.id.trim() : "";
			const result = mutateJobs((jobs) => {
				let changed = false;
				for (const j of Object.values(jobs)) {
					if (!j.done) {
						const st = refreshJob(jobs, j);
						if (st.changed) changed = true;
					}
				}
				const ids = Object.keys(jobs).sort((a, b) => jobs[b].startedAt - jobs[a].startedAt);
				if (ids.length === 0) {
					return { changed, value: { text: "No background jobs.", details: {} } };
				}

				let selected: Job[];
				if (rawId) {
					const matches = matchJobs(jobs, rawId);
					if (matches.length === 0) {
						return {
							changed,
							value: {
								text: `Unknown job: ${rawId}. Known jobs: ${recentIds(jobs) || "(none)"}`,
								details: { error: true },
							},
						};
					}
					if (matches.length > 1) {
						return {
							changed,
							value: {
								text: `Job id "${rawId}" is ambiguous: ${matches.map((m) => m.id).join(", ")}`,
								details: { error: true },
							},
						};
					}
					selected = [matches[0]];
				} else {
					const runningIds = ids.filter((id) => jobState(jobs[id]).status === "running");
					const finishedIds = ids.filter((id) => jobState(jobs[id]).status !== "running");
					selected = [...runningIds, ...finishedIds.slice(0, 15)].map((id) => jobs[id]);
				}

				const now = Date.now();
				const lines: string[] = [];
				if (!rawId) {
					const running = ids.filter((id) => jobState(jobs[id]).status === "running").length;
					lines.push(
						`Background jobs: ${running} running, ${ids.length} total (showing ${selected.length} most recent; running first):`,
					);
				}

				for (const j of selected) {
					const st = refreshJob(jobs, j);
					if (st.changed) changed = true;
					if (!rawId) {
						lines.push(oneLineJob(j, st, now));
					} else {
						lines.push(...jobDetailLines(j, st, now));
						lines.push(`--- output tail ---`);
						lines.push(tail(jobsPath(j.id), 8000) || "(no output yet)");
					}
					if (st.status !== "running") {
						unwatchJob(j.id);
						if (isOwnedJob(j) && j.notified !== true) {
							j.notified = true;
							changed = true;
						}
					}
				}

				return {
					changed,
					value: {
						text: lines.join("\n"),
						details: {
							jobs: selected.map((j) => {
								const st = jobState(j);
								return { id: j.id, status: st.status, exitCode: st.exitCode, reason: st.reason };
							}),
						},
					},
				};
			});
			updateStatusUi(ctx?.ui);
			return textResult(result.text, result.details);
		},
	});

	// ---------------------------------------------------------------------
	// bg_kill
	// ---------------------------------------------------------------------
	pi.registerTool({
		name: "bg_kill",
		label: "bg_kill",
		description:
			"Kill a running background job (the whole process tree) by id or unique prefix. The job is marked finished with exit code -1 and reason killed.",
		promptSnippet: "Stop a background job by id",
		promptGuidelines: [],
		parameters: Type.Object({
			id: Type.String({ description: "Job id or unique prefix to kill" }),
		}),
		async execute(_id, params, _signal, _onUpdate, ctx) {
			const rawId = String((params as any)?.id ?? "").trim();
			const res = killJob(rawId);
			updateStatusUi(ctx?.ui);
			requestMonitorSoon();
			return textResult(res.text, res.details);
		},
	});

	// ---------------------------------------------------------------------
	// bg_waitjob (interruptible)
	// ---------------------------------------------------------------------
	pi.registerTool({
		name: "bg_waitjob",
		label: "bg_waitjob",
		description:
			"Wait for background job(s) from bg_run to finish. Pass id (exact or unique prefix) for one job, or all:true for every job active at call time. Returns when the job(s) complete, stall with no output (stall warning), the process disappears, timeoutMs elapses, or the wait is interrupted (Escape). Interrupting only stops waiting — the job keeps running in the background and will still wake you when it finishes. Persistent/server jobs are skipped with a note instead of blocking the wait.",
		promptSnippet: "Wait interruptibly for background job(s) to finish and show their output tail",
		promptGuidelines: [
			"bg_waitjob returns early with a stall warning if a job produces no output; inspect with bg_status then decide whether to keep waiting or bg_kill.",
			"bg_waitjob does not block on persistent/server jobs (it returns immediately with a note); check a server with bg_status or stop it with bg_kill.",
		],
		parameters: Type.Object({
			id: Type.Optional(Type.String({ description: "Job id or unique prefix." })),
			all: Type.Optional(Type.Boolean({ description: "Wait for all jobs active at call time." })),
			timeoutMs: Type.Optional(Type.Number({ description: "Max wait in ms (default 30 min)." })),
		}),
		async execute(_id, params, signal, _onUpdate, ctx) {
			const p = (params ?? {}) as { id?: string; all?: boolean; timeoutMs?: number };
			const signalArg = signal as AbortSignal | undefined;

			let waitMs = DEFAULT_WAIT_MS;
			if (p.timeoutMs !== undefined) {
				if (typeof p.timeoutMs !== "number" || !Number.isFinite(p.timeoutMs) || p.timeoutMs < 0) {
					return textResult("Error: timeoutMs must be a non-negative number of milliseconds.", {
						error: true,
					});
				}
				waitMs = Math.min(p.timeoutMs, MAX_WAIT_MS);
			}

			const jobs = load();
			let targets: Job[];
			if (p.all) {
				targets = Object.values(jobs).filter((j) => jobState(j).status === "running");
			} else if (p.id && String(p.id).trim()) {
				const matches = matchJobs(jobs, String(p.id));
				if (matches.length === 0) {
					return textResult(
						`No bg job matches "${p.id}". Known jobs: ${recentIds(jobs) || "(none)"}`,
						{ error: true },
					);
				}
				if (matches.length > 1) {
					return textResult(
						`Prefix "${p.id}" is ambiguous: ${matches.map((m) => m.id).join(", ")}`,
						{ error: true },
					);
				}
				targets = matches;
			} else {
				return textResult("Provide id (or unique prefix) or all:true.", { error: true });
			}

			if (targets.length === 0) {
				return textResult("Nothing to wait for — no matching active background jobs.", {});
			}

			// Small agents sometimes call bg_waitjob on a server. Waiting can never
			// finish on its own, so skip persistent jobs and return a clear note.
			const skippedPersistent = targets.filter((t) => jobState(t).status === "running" && isPersistentJob(t));
			let waitTargets = targets;
			if (skippedPersistent.length > 0) {
				waitTargets = targets.filter((t) => !skippedPersistent.some((s) => s.id === t.id));
				if (waitTargets.length === 0) {
					const lines: string[] = [];
					lines.push(
						skippedPersistent.length === 1
							? "(not waiting: this is a persistent/server job that will keep running until stopped)"
							: `(not waiting: ${skippedPersistent.length} persistent/server jobs that will keep running until stopped)`,
					);
					for (const j of skippedPersistent) {
						const st = jobState(j);
						lines.push(`[${stateLabel(st, j)}] ${j.id} (${jobLabel(j, 80)})`);
						lines.push(`Inspect: bg_status id=${j.id} · Stop: bg_kill id=${j.id}`);
					}
					return textResult(lines.join("\n"), {
						jobIds: skippedPersistent.map((j) => j.id),
						jobId: skippedPersistent[0].id,
						interrupted: false,
						timedOut: false,
						skippedPersistent: true,
						errors: [],
						stalled: [],
						longRunning: [],
						statuses: skippedPersistent.map((j) => {
							const st = jobState(j);
							return { id: j.id, status: st.status, exitCode: st.exitCode, reason: st.reason };
						}),
					});
				}
			}

			const targetIds = waitTargets.map((t) => t.id);
			const waitStarted = Date.now();
			const deadline = waitStarted + waitMs;
			let interrupted = false;
			let timedOut = false;

			// Keep watching even if this wait is interrupted or times out.
			for (const t of waitTargets) {
				if (jobState(t).status === "running") watchJob(t.id, ctx?.ui);
			}

			// Tell the monitor we own the wake-up for these jobs while we wait.
			const subscribed: string[] = [];
			for (const t of waitTargets) {
				if (jobState(t).status === "running") {
					waitSubscriptions.set(t.id, (waitSubscriptions.get(t.id) ?? 0) + 1);
					subscribed.push(t.id);
				}
			}

			let warningTriggered: string[] = [];
			let errorTriggered: string[] = [];
			try {
				while (true) {
					if (signalArg?.aborted) {
						interrupted = true;
						break;
					}
					const fresh = load();
					const now = Date.now();
					const pending = targetIds
						.map((id) => fresh[id])
						.filter((j): j is Job => !!j)
						.filter((j) => jobState(j).status === "running");
					if (pending.length === 0) break;

					const errorIds = pending
						.filter((j) => !!j.errorSummary && j.errorNotifiedAt === undefined)
						.map((j) => j.id);
					if (errorIds.length > 0) {
						errorTriggered = errorIds;
						break;
					}

					const dueIds: string[] = [];
					for (const j of pending) {
						const idleInfo = idleWarningInfo(j, now);
						if (idleInfo && idleInfo.due) dueIds.push(j.id);
						const longInfo = longWarningInfo(j, now);
						if (longInfo && longInfo.due) dueIds.push(j.id);
					}
					if (dueIds.length > 0) {
						warningTriggered = Array.from(new Set(dueIds));
						break;
					}

					const remaining = deadline - Date.now();
					if (remaining <= 0) {
						timedOut = true;
						break;
					}
					const completedSlice = await abortableSleep(Math.min(remaining, SLEEP_SLICE_MS), signalArg);
					if (!completedSlice) {
						interrupted = true;
						break;
					}
				}
			} finally {
				for (const id of subscribed) {
					const n = (waitSubscriptions.get(id) ?? 0) - 1;
					if (n <= 0) waitSubscriptions.delete(id);
					else waitSubscriptions.set(id, n);
				}
			}

			const finalResult = mutateJobs((fresh) => {
				let changed = false;
				const now = Date.now();
				const lines: string[] = [];
				if (interrupted) {
					lines.push(
						`(wait interrupted after ${fmtDuration(Date.now() - waitStarted)} — job(s) keep running in the background and will still wake you when finished)`,
					);
				} else if (timedOut) {
					lines.push(
						`(wait timed out after ${fmtDuration(Date.now() - waitStarted)} — job(s) still running in the background; you will be notified when they finish, print error-like output, or stall)`,
					);
				}
				const statuses: { id: string; status: JobStatusKind; exitCode: number | null; reason?: string }[] = [];
				const stalledItems: StallItem[] = [];
				const longItems: LongItem[] = [];
				const errorItems: ErrorItem[] = [];
				const runningAfter: string[] = [];

				for (const id of targetIds) {
					const j = fresh[id] ?? waitTargets.find((t) => t.id === id);
					if (!j) continue;
					const st = refreshJob(fresh, j);
					if (st.changed) changed = true;
					statuses.push({ id: j.id, status: st.status, exitCode: st.exitCode, reason: st.reason });
					lines.push(`[${stateLabel(st, j)}] ${j.id} (${jobLabel(j, 80)})`);
					if (st.status === "running") {
						runningAfter.push(j.id);
						const runtimeMs = Math.max(0, now - j.startedAt);
						if (j.errorSummary && j.errorNotifiedAt === undefined) {
							j.errorNotifiedAt = now;
							changed = true;
							errorItems.push({ job: { ...j }, line: j.errorSummary, runtimeMs });
							lines.push(`ERROR-LIKE OUTPUT DETECTED: ${j.errorSummary}`);
							lines.push(`It has NOT exited, so it may be stuck waiting after failing. Inspect or stop: bg_kill id=${j.id}`);
						} else if (j.errorSummary) {
							lines.push(`note: error-like output already detected: ${j.errorSummary}`);
						}
						if (warningTriggered.includes(j.id)) {
							const idleInfo = idleWarningInfo(j, now);
							if (idleInfo && idleInfo.due) {
								markIdleWarning(j, now, idleInfo);
								changed = true;
								stalledItems.push({
									job: { ...j },
									idleMs: idleInfo.idleMs,
									warningNumber: idleInfo.warningNumber,
									runtimeMs,
								});
								lines.push(
									`WARNING: no output for ${fmtDuration(idleInfo.idleMs)} (running ${fmtDuration(runtimeMs)}) — job may be stalled/hung.`,
								);
							}
							const longInfo = longWarningInfo(j, now);
							if (longInfo && longInfo.due) {
								j.longNotifyCount = longInfo.warningNumber;
								j.longNotifiedAt = now;
								changed = true;
								longItems.push({
									job: { ...j },
									runtimeMs: longInfo.runtimeMs,
									warningNumber: longInfo.warningNumber,
								});
								lines.push(
									`WARNING: job has been running for ${fmtDuration(longInfo.runtimeMs)} (long-running).`,
								);
							}
							lines.push(
								`If this is hung: bg_kill id=${j.id} · If it is a legitimate server: restart with persistent:true.`,
							);
						} else if (isPersistentJob(j)) {
							lines.push(`note: persistent/server job (stall warnings suppressed).`);
						} else if (!isQuietExpected(j.command)) {
							const warnMs = j.idleWarnMs !== undefined ? j.idleWarnMs : getIdleWarnMs();
							const idleNow = idleMsOf(j, now);
							if (warnMs > 0 && idleNow >= warnMs) {
								lines.push(`note: no output for ${fmtDuration(idleNow)} (stall watchdog active).`);
							}
						}
						lines.push(`--- output ---\n${tail(jobsPath(j.id), 6000) || "(no output)"}`);
					} else {
						unwatchJob(j.id);
						if (isOwnedJob(j) && j.notified !== true) {
							j.notified = true;
							changed = true;
						}
						lines.push(`--- output ---\n${tail(jobsPath(j.id), 6000) || "(no output)"}`);
					}
				}
				return {
					changed,
					value: { text: lines.join("\n"), statuses, stalledItems, longItems, errorItems, runningAfter },
				};
			});

			// Re-arm the monitor for jobs still running after an interrupt/timeout.
			for (const id of finalResult.runningAfter) watchJob(id, ctx?.ui);
			updateStatusUi(ctx?.ui);
			requestMonitorSoon();

			void errorTriggered;
			let finalText = finalResult.text;
			if (skippedPersistent.length > 0) {
				const notes = skippedPersistent.map(
					(j) =>
						`(skipped persistent/server job ${j.id} (${jobLabel(j, 80)}) — still running; inspect: bg_status id=${j.id} · stop: bg_kill id=${j.id})`,
				);
				finalText = [...notes, finalText].join("\n");
			}
			return textResult(finalText, {
				jobIds: targetIds,
				jobId: targetIds[0],
				interrupted,
				timedOut,
				skippedPersistent: skippedPersistent.map((j) => j.id),
				errors: finalResult.errorItems.map((e) => ({ jobId: e.job.id, line: e.line })),
				stalled: finalResult.stalledItems.map((s) => s.job.id),
				longRunning: finalResult.longItems.map((l) => l.job.id),
				statuses: finalResult.statuses,
			});
		},
	});

	function pruneFinishedJobs(maxAgeDays?: number): { text: string; count: number; files: number; bytes: number } {
		const effectiveDays = maxAgeDays !== undefined && maxAgeDays > 0 ? maxAgeDays : undefined;
		const cutoff = effectiveDays !== undefined ? Date.now() - effectiveDays * 24 * 60 * 60 * 1000 : undefined;
		return mutateJobs((jobs) => {
			let changed = false;
			let removed = 0;
			let filesRemoved = 0;
			let bytesFreed = 0;
			let keptActive = 0;
			for (const [id, j] of Object.entries(jobs)) {
				const st = refreshJob(jobs, j);
				if (st.changed) changed = true;
				if (st.status === "running" || (waitSubscriptions.get(id) ?? 0) > 0) {
					keptActive++;
					continue;
				}
				const when = j.finishedAt ?? st.finishedAt ?? j.startedAt ?? 0;
				if (cutoff !== undefined && when >= cutoff) continue;
				for (const f of [jobsPath(id), statusPath(id), runnerPath(id), errorPath(id), pidPath(id), scriptPath(id)]) {
					try {
						bytesFreed += statSync(f).size;
						filesRemoved++;
					} catch {
						/* missing file */
					}
					try {
						rmSync(f, { force: true });
					} catch {
						/* ignore */
					}
				}
				delete jobs[id];
				unwatchJob(id);
				errorScanOffsets.delete(id);
				removed++;
				changed = true;
			}
			const bits: string[] = [];
			if (removed > 0) {
				bits.push(
					`Pruned ${removed} finished job${removed === 1 ? "" : "s"} (${filesRemoved} file${filesRemoved === 1 ? "" : "s"}, ${formatBytes(bytesFreed)} freed).`,
				);
			} else if (effectiveDays !== undefined) {
				bits.push(`No finished jobs older than ${effectiveDays} day${effectiveDays === 1 ? "" : "s"} to prune.`);
			} else {
				bits.push("No finished jobs to prune.");
			}
			if (keptActive > 0) bits.push(`Kept ${keptActive} active job${keptActive === 1 ? "" : "s"}.`);
			return { changed, value: { text: bits.join(" "), count: removed, files: filesRemoved, bytes: bytesFreed } };
		});
	}

	// ---------------------------------------------------------------------
	// /bg command: visibility + manual control
	// ---------------------------------------------------------------------
	async function showTextInUi(ctx: any, title: string, text: string): Promise<void> {
		if (ctx?.hasUI) {
			try {
				await ctx.ui.editor(title, text);
				return;
			} catch {
				/* fall through to notify */
			}
		}
		try {
			ctx?.ui?.notify(text.length > 1800 ? `...${text.slice(-1800)}` : text, "info");
		} catch {
			/* ignore */
		}
	}

	pi.registerCommand("bg", {
		description: "List, inspect, kill, or prune background jobs",
		getArgumentCompletions: (prefix) => {
			const opts = ["list", "show", "kill", "prune"];
			const f = opts.filter((o) => o.startsWith(prefix.trim()));
			return f.length > 0 ? f.map((value) => ({ value, label: value })) : null;
		},
		handler: async (args, ctx) => {
			rememberUi(ctx?.ui);
			const raw = String(args ?? "").trim();
			const parts = raw.split(/\s+/).filter(Boolean);
			const sub = (parts[0] ?? "").toLowerCase();

			if (sub === "prune") {
				const rest = parts.slice(1);
				let maxAgeDays: number | undefined;
				if (rest.length > 0) {
					const token = rest[0].toLowerCase();
					if (rest.length === 1 && (token === "logs" || token === "all")) {
						maxAgeDays = undefined;
					} else if (rest.length === 1 && /^\d+(?:\.\d+)?$/.test(token)) {
						maxAgeDays = Number(token);
						if (!Number.isFinite(maxAgeDays) || maxAgeDays < 0) {
							ctx.ui.notify("Usage: /bg prune [days] (omit days or use 0 for all finished jobs)", "warning");
							return;
						}
					} else {
						ctx.ui.notify("Usage: /bg prune [days] (omit days or use 0 for all finished jobs)", "warning");
						return;
					}
				}
				const res = pruneFinishedJobs(maxAgeDays);
				ctx.ui.notify(res.text, "info");
				updateStatusUi(ctx?.ui);
				return;
			}

			if (sub === "kill") {
				const id = parts.slice(1).join(" ");
				if (!id) {
					ctx.ui.notify("Usage: /bg kill <id>", "warning");
					return;
				}
				const res = killJob(id);
				ctx.ui.notify(res.text, res.error ? "warning" : "info");
				updateStatusUi(ctx?.ui);
				return;
			}

			if (sub === "show" || sub === "status") {
				const id = parts.slice(1).join(" ");
				if (!id) {
					ctx.ui.notify("Usage: /bg show <id>", "warning");
					return;
				}
				const res = jobSummaryText(id);
				if (res.error) {
					ctx.ui.notify(res.text, "warning");
					return;
				}
				await showTextInUi(ctx, `Job ${id} — Esc to close`, res.text);
				updateStatusUi(ctx?.ui);
				return;
			}

			if (sub !== "" && sub !== "list" && sub !== "ls") {
				ctx.ui.notify("Usage: /bg [list | show <id> | kill <id> | prune [days]]", "info");
				return;
			}

			const jobs = load();
			for (const j of Object.values(jobs)) {
				if (!j.done && jobState(j).status !== "running") refreshJob(jobs, j);
			}
			const now = Date.now();
			const running = Object.values(jobs)
				.filter((j) => jobState(j).status === "running")
				.sort((a, b) => a.startedAt - b.startedAt);
			if (running.length === 0) {
				const finishedCount = Object.values(jobs).filter((j) => jobState(j).status !== "running").length;
				ctx.ui.notify(
					finishedCount > 0
						? `No background jobs running. ${finishedCount} finished job${finishedCount === 1 ? "" : "s"} logged; use /bg prune to remove them.`
						: "No background jobs running.",
					"info",
				);
				return;
			}
			if (!ctx.hasUI) {
				const lines = running.map((j) => oneLineJob(j, jobState(j), now));
				ctx.ui.notify(lines.join("\n"), "info");
				return;
			}
			const entries = running.map((j) => ({
				id: j.id,
				label: oneLineJob(j, jobState(j), now),
			}));
			const picked = await ctx.ui.select("Background jobs (running)", entries.map((e) => e.label));
			if (!picked) return;
			const entry = entries.find((e) => e.label === picked);
			if (!entry) return;
			const action = await ctx.ui.select(`Job ${entry.id}`, [
				"Show output tail",
				"Kill job",
				"Put log path in editor",
				"Cancel",
			]);
			if (!action || action === "Cancel") return;
			if (action === "Kill job") {
				const res = killJob(entry.id);
				ctx.ui.notify(res.text, res.error ? "warning" : "info");
				updateStatusUi(ctx?.ui);
				return;
			}
			if (action === "Put log path in editor") {
				try {
					ctx.ui.setEditorText(jobsPath(entry.id));
				} catch {
					ctx.ui.notify(jobsPath(entry.id), "info");
				}
				return;
			}
			if (action === "Show output tail") {
				const res = jobSummaryText(entry.id);
				await showTextInUi(ctx, `Job ${entry.id} — Esc to close`, res.text);
				updateStatusUi(ctx?.ui);
			}
		},
	});

	// ---------------------------------------------------------------------
	// Foreground bash override: detachable / auto-background
	// ---------------------------------------------------------------------
	const baseBash = createBashTool(process.cwd());
	const baseGuidelines: string[] = Array.isArray((baseBash as any).promptGuidelines)
		? [...(baseBash as any).promptGuidelines]
		: [];

	async function runBashTool(
		toolCallId: string,
		params: any,
		signal: AbortSignal | undefined,
		onUpdate: ((partial: any) => void) | undefined,
		ctx: any,
	): Promise<any> {
		const startedAt = Date.now();
		const startedPerf = performance.now();
		const cwd = ctx?.cwd ?? process.cwd();
		const sessionId = getSessionIdSafe(ctx);
		const settings = getSettingsSafe();
		const commandParam = String(params?.command ?? "");

		ensureDir();
		const id = newJobId(load());
		const logPath = jobsPath(id);
		const statusFile = statusPath(id);
		const maxLogBytes = getMaxLogBytes();
		const logTruncationNote = maxLogBytes > 0 ? makeLogTruncationNote(maxLogBytes) : "";
		let logBytes = 0;
		let logFd: number | null = null;
		try {
			writeFileSync(statusFile, "__RUNNING__");
			logFd = openSync(logPath, "w");
		} catch {
			/* best effort; run in foreground without backgrounding support */
		}

		let state: "pending" | "running" | "detached" | "done" = "pending";
		let child: ChildProcess | null = null;
		let pid: number | null = null;
		let timedOut = false;
		let timeoutSecs: number | undefined;
		let autoTimer: ReturnType<typeof setTimeout> | undefined;
		let timeoutTimer: ReturnType<typeof setTimeout> | undefined;
		let removeAbortListener: (() => void) | undefined;
		let resolveDetach: (() => void) | undefined;
		let fgErrorCarry = "";
		let fgErrorLine: string | undefined;
		const detachPromise = new Promise<"detached">((resolvePromise) => {
			resolveDetach = () => resolvePromise("detached");
		});

		const scanForegroundChunk = (chunk: Buffer) => {
			if (fgErrorLine) return;
			const text = fgErrorCarry + chunk.toString("utf8");
			const parts = text.split(/\r\n|\n|\r/);
			fgErrorCarry = parts.pop() || "";
			if (fgErrorCarry.length > 4096) fgErrorCarry = fgErrorCarry.slice(-4096);
			for (const line of parts) {
				const matched = matchErrorLine(line, DEFAULT_ERROR_PATTERNS);
				if (matched) {
					fgErrorLine = matched;
					break;
				}
			}
			if (!fgErrorLine && fgErrorCarry) {
				const matched = matchErrorLine(fgErrorCarry, DEFAULT_ERROR_PATTERNS);
				if (matched) fgErrorLine = matched;
			}
			if (fgErrorLine && state === "detached") {
				try {
					writeFileSync(errorPath(id), fgErrorLine);
				} catch {
					/* ignore */
				}
			}
		};
		const writeAllLog = (fd: number, buf: Buffer) => {
			let offset = 0;
			while (offset < buf.length) {
				const n = writeSync(fd, buf, offset, buf.length - offset);
				if (n <= 0) break;
				offset += n;
			}
		};
		const writeLog = (chunk: Buffer | string) => {
			if (logFd === null) return;
			const buf = Buffer.isBuffer(chunk) ? chunk : Buffer.from(String(chunk));
			if (!buf.length) return;
			if (maxLogBytes <= 0 || logBytes + buf.length <= maxLogBytes) {
				try {
					writeAllLog(logFd, buf);
					logBytes += buf.length;
				} catch {
					/* ignore disk errors */
				}
				return;
			}
			try {
				closeSync(logFd);
			} catch {
				/* ignore */
			}
			logFd = null;
			try {
				logFd = openSync(logPath, "w");
				logBytes = 0;
				let header = Buffer.from(logTruncationNote);
				if (header.length >= maxLogBytes) header = header.subarray(0, maxLogBytes);
				if (header.length) {
					writeAllLog(logFd, header);
					logBytes += header.length;
				}
				const room = maxLogBytes - logBytes;
				let tailBuf = buf;
				if (tailBuf.length > room) tailBuf = tailBuf.subarray(tailBuf.length - room);
				if (tailBuf.length) {
					writeAllLog(logFd, tailBuf);
					logBytes += tailBuf.length;
				}
			} catch {
				logFd = null;
			}
		};
		const closeLog = () => {
			if (logFd !== null) {
				try {
					closeSync(logFd);
				} catch {
					/* ignore */
				}
				logFd = null;
			}
		};
		const removeScriptFile = () => {
			try {
				rmSync(scriptPath(id), { force: true });
			} catch {
				/* ignore */
			}
		};
		const removeTempFiles = () => {
			for (const f of [logPath, statusFile, errorPath(id), pidPath(id), scriptPath(id)]) {
				try {
					rmSync(f, { force: true });
				} catch {
					/* ignore */
				}
			}
		};
		const clearAutoTimer = () => {
			if (autoTimer !== undefined) {
				clearTimeout(autoTimer);
				autoTimer = undefined;
			}
		};
		const clearTimeoutTimer = () => {
			if (timeoutTimer !== undefined) {
				clearTimeout(timeoutTimer);
				timeoutTimer = undefined;
			}
		};
		const dropAbortListener = () => {
			if (removeAbortListener) {
				try {
					removeAbortListener();
				} catch {
					/* ignore */
				}
				removeAbortListener = undefined;
			}
		};
		const cleanupAll = () => {
			clearAutoTimer();
			clearTimeoutTimer();
			dropAbortListener();
		};

		let finalCommand = commandParam;
		const handle: FgHandle = {
			id,
			command: commandParam,
			cwd,
			startedAt,
			pid: null,
			isBackgroundable: () => state === "running" && pid !== null && child !== null && logFd !== null,
			background: () => {
				if (!handle.isBackgroundable()) return null;
				const jobPid = pid as number;
				state = "detached";
				clearAutoTimer();
				dropAbortListener();
				activeFg.delete(handle);
				const job: Job = {
					id,
					command: finalCommand,
					cwd: handle.cwd,
					pid: jobPid,
					startedAt,
					done: false,
					exitCode: null,
					source: "bash",
					notified: false,
					...(sessionId ? { sessionId } : {}),
					...(fgErrorLine ? { errorSummary: fgErrorLine, errorDetectedAt: Date.now() } : {}),
				};
				try {
					mutateJobs((jobs) => {
						jobs[id] = job;
						return { changed: true, value: undefined };
					});
				} catch {
					/* ignore */
				}
				watchJob(id, ctx?.ui);
				updateStatusUi(ctx?.ui);
				resolveDetach?.();
				return job;
			},
		};

		const failStart = (reject: (err: any) => void, err: unknown) => {
			state = "done";
			activeFg.delete(handle);
			cleanupAll();
			closeLog();
			removeTempFiles();
			reject(err);
		};

		const operations: BashOperations = {
			exec: (command, execCwd, execOptions) =>
				new Promise((resolveExec, rejectExec) => {
					const { onData, signal: execSignal, timeout, env } = execOptions;
					finalCommand = command;
					handle.command = command;
					handle.cwd = execCwd;
					timeoutSecs = timeout;

					if (execSignal?.aborted) {
						failStart(rejectExec, new Error("aborted"));
						return;
					}
					if (timeout !== undefined) {
						if (typeof timeout !== "number" || !Number.isFinite(timeout) || timeout <= 0) {
							failStart(rejectExec, new Error("Invalid timeout: must be a finite number of seconds"));
							return;
						}
						if (timeout * 1000 > MAX_TIMER_MS) {
							failStart(rejectExec, new Error(`Invalid timeout: maximum is ${MAX_TIMER_MS / 1000} seconds`));
							return;
						}
					}
					let shellCfg: ReturnType<typeof getShellConfig>;
					try {
						shellCfg = getShellConfig(settings.shellPath);
					} catch (err) {
						failStart(rejectExec, err);
						return;
					}
					try {
						if (!statSync(execCwd).isDirectory()) throw new Error("not a directory");
					} catch {
						failStart(
							rejectExec,
							new Error(`Working directory does not exist: ${execCwd}\nCannot execute bash commands.`),
						);
						return;
					}

					const commandTransport = (shellCfg as any).commandTransport as "stdin" | "env" | undefined;
					const commandFromStdin = commandTransport === "stdin";
					const commandFromEnv = commandTransport === "env";
					const commandEnvVar = getShellCommandEnvVar();
					const useScriptFile = needsScriptFileTransport(shellCfg.shell);
					const execCommand = command;
					let childProc: ChildProcess;
					try {
						if (useScriptFile) writeFileSync(scriptPath(id), prepareScriptContent(execCommand), "utf-8");
						childProc = spawn(
							resolveShellExecutable(shellCfg.shell),
							useScriptFile
								? [bashScriptArg(scriptPath(id))]
								: commandFromStdin || commandFromEnv
									? shellCfg.args
									: [...shellCfg.args, execCommand],
							{
								cwd: execCwd,
								detached: process.platform !== "win32",
								env: commandFromEnv
									? { ...(env ?? process.env), [commandEnvVar]: execCommand }
									: env ?? process.env,
								stdio: [commandFromStdin ? "pipe" : "ignore", "pipe", "pipe"],
								windowsHide: true,
								shell: false,
							},
						);
					} catch (err) {
						failStart(rejectExec, err);
						return;
					}
					if (commandFromStdin) {
						childProc.stdin?.on("error", () => {});
						childProc.stdin?.end(command);
					}

					child = childProc;
					pid = childProc.pid ?? null;
					handle.pid = pid;
					state = "running";
					if (pid !== null) activeFg.add(handle);

					const handleData = (chunk: Buffer) => {
						scanForegroundChunk(chunk);
						writeLog(chunk);
						if (state !== "detached") {
							try {
								onData(chunk);
							} catch {
								/* ignore */
							}
						}
					};
					childProc.stdout?.on("data", handleData);
					childProc.stderr?.on("data", handleData);

					if (execSignal) {
						const onAbort = () => {
							if (state === "running" && pid !== null) killTree(pid);
						};
						if (execSignal.aborted) onAbort();
						else {
							execSignal.addEventListener("abort", onAbort, { once: true });
							removeAbortListener = () => execSignal.removeEventListener("abort", onAbort);
						}
					}

					if (timeout !== undefined) {
						timeoutTimer = setTimeout(() => {
							timedOut = true;
							if (pid !== null) killTree(pid);
						}, Math.min(timeout * 1000, MAX_TIMER_MS));
					}

					if (AUTO_BG_MS > 0 && state === "running") {
						autoTimer = setTimeout(() => {
							handle.background();
						}, AUTO_BG_MS);
						(autoTimer as any).unref?.();
					}

					const onFinished = (rawCode: number | null) => {
						let code: number;
						if (timedOut) code = 124;
						else if (rawCode !== null && rawCode !== undefined) code = rawCode;
						else {
							const sig = childProc.signalCode;
							code = sig ? 128 + ((osConstants.signals as any)[sig] ?? 0) : 1;
						}
						const reason = timedOut ? "timeout" : "";
						const wasDetached = state === "detached";
						cleanupAll();
						if (wasDetached) {
							closeLog();
							removeScriptFile();
							writeStatusIfRunning(statusFile, code, reason || undefined);
							try {
								mutateJobs((jobs) => {
									const j = jobs[id];
									if (j && !j.done) {
										j.done = true;
										j.exitCode = code;
										j.reason = reason || undefined;
										j.finishedAt = Date.now();
										return { changed: true, value: undefined };
									}
									return { changed: false, value: undefined };
								});
							} catch {
								/* ignore */
							}
							updateStatusUi();
							requestMonitorSoon();
							resolveExec({ exitCode: code });
							return;
						}
						state = "done";
						activeFg.delete(handle);
						closeLog();
						removeTempFiles();
						if (execSignal?.aborted) rejectExec(new Error("aborted"));
						else if (timedOut) rejectExec(new Error(`timeout:${timeoutSecs}`));
						else resolveExec({ exitCode: code });
					};

					const onFailed = (err: unknown) => {
						const wasDetached = state === "detached";
						cleanupAll();
						if (wasDetached) {
							closeLog();
							removeScriptFile();
							writeStatusIfRunning(statusFile, 127, "spawn-error");
							try {
								mutateJobs((jobs) => {
									const j = jobs[id];
									if (j && !j.done) {
										j.done = true;
										j.exitCode = 127;
										j.reason = "spawn-error";
										j.finishedAt = Date.now();
										return { changed: true, value: undefined };
									}
									return { changed: false, value: undefined };
								});
							} catch {
								/* ignore */
							}
							updateStatusUi();
							requestMonitorSoon();
							resolveExec({ exitCode: 127 });
							return;
						}
						state = "done";
						activeFg.delete(handle);
						closeLog();
						removeTempFiles();
						rejectExec(err);
					};

					waitForProcessEnd(childProc).then(onFinished, onFailed);
				}),
		};

		const innerTool = createBashTool(cwd, {
			operations,
			shellPath: settings.shellPath,
			commandPrefix: settings.shellCommandPrefix,
		});
		const innerPromise = innerTool.execute(
			toolCallId,
			params,
			signal,
			(partial: any) => {
				if (state === "pending" || state === "running") {
					try {
						onUpdate?.(partial);
					} catch {
						/* ignore */
					}
				}
			},
			ctx,
		);
		// Avoid unhandled rejections if the process fails after we detached.
		innerPromise.catch(() => {});

		try {
			const winner = await Promise.race([
				innerPromise.then((result) => ({ kind: "result" as const, result })),
				detachPromise.then(() => ({ kind: "detached" as const })),
			]);
			if (winner.kind === "detached") {
				const elapsedSeconds = Math.round((performance.now() - startedPerf) / 100) / 10;
				const out = tail(logPath, 2500) || "(no output yet)";
				const text =
					`Command moved to background as job ${id} (pid ${pid ?? "?"}).\n` +
					`It keeps running; you will be notified automatically when it finishes or stalls.\n` +
					`Check progress: bg_status id=${id} · stop: bg_kill id=${id}\n` +
					`--- output so far ---\n${out}`;
				return {
					content: [{ type: "text" as const, text }],
					details: { jobId: id, backgrounded: true },
					structuredContent: {
						output: text,
						truncated: false,
						exit_code: 0,
						wall_time_seconds: elapsedSeconds,
					},
				};
			}
			return winner.result;
		} finally {
			if (state !== "detached") {
				state = "done";
				activeFg.delete(handle);
				cleanupAll();
				closeLog();
				removeTempFiles();
			}
		}
	}

	pi.registerTool({
		...baseBash,
		name: "bash",
		label: "bash",
		promptGuidelines: [
			...baseGuidelines,
			"Use bash directly for quick commands expected to finish within ~30 seconds. Long-running bash commands are automatically moved to a background job after 30 seconds (or immediately if the user moves them), and you will be woken when they finish, stall, or run unusually long; prefer bg_run when you already know a command will take longer.",
			"If a bash result says the command was moved to a background job, do NOT re-run it — check bg_status or wait for the completion notification.",
		],
		execute: runBashTool as any,
	});

	// ---------------------------------------------------------------------
	// Script-file transport for MSYS/Cygwin bash (also used by ! commands)
	// ---------------------------------------------------------------------
	// pi resolves Git Bash on Windows and invokes it as `bash -c <command>`.
	// MSYS parses that command line itself and halves every run of backslashes,
	// which silently corrupts heredocs, Python/JS escapes, regexes and Windows
	// paths - the model sees mangled source it wrote itself. Writing the command
	// to a file and running `bash <file>` keeps the bytes exactly as sent.
	function createScriptFileOperations(): BashOperations {
		return {
			exec: (command, execCwd, execOptions) =>
				new Promise((resolveExec, rejectExec) => {
					const { onData, signal, timeout, env } = execOptions;
					if (signal?.aborted) {
						rejectExec(new Error("aborted"));
						return;
					}
					if (timeout !== undefined && (typeof timeout !== "number" || !Number.isFinite(timeout) || timeout <= 0)) {
						rejectExec(new Error("Invalid timeout: must be a finite number of seconds"));
						return;
					}
					const settings = getSettingsSafe();
					let shellCfg: ReturnType<typeof getShellConfig>;
					try {
						shellCfg = getShellConfig(settings.shellPath);
					} catch (err) {
						rejectExec(err);
						return;
					}
					ensureDir();
					const file = scriptPath(newJobId(load()));
					const cleanup = () => {
						try {
							rmSync(file, { force: true });
						} catch {
							/* ignore */
						}
					};
					let child: ChildProcess;
					try {
						writeFileSync(file, prepareScriptContent(command), "utf-8");
						child = spawn(resolveShellExecutable(shellCfg.shell), [bashScriptArg(file)], {
							cwd: execCwd,
							detached: process.platform !== "win32",
							env: env ?? process.env,
							stdio: ["ignore", "pipe", "pipe"],
							windowsHide: true,
							shell: false,
						});
					} catch (err) {
						cleanup();
						rejectExec(err);
						return;
					}
					let timedOut = false;
					const timer =
						timeout !== undefined
							? setTimeout(
									() => {
										timedOut = true;
										if (child.pid) killTree(child.pid);
									},
									Math.min(timeout * 1000, MAX_TIMER_MS),
								)
							: undefined;
					const onAbort = () => {
						if (child.pid) killTree(child.pid);
					};
					if (signal) {
						if (signal.aborted) onAbort();
						else signal.addEventListener("abort", onAbort, { once: true });
					}
					child.stdout?.on("data", (chunk: Buffer) => onData(chunk));
					child.stderr?.on("data", (chunk: Buffer) => onData(chunk));
					const settle = () => {
						if (timer) clearTimeout(timer);
						if (signal) signal.removeEventListener("abort", onAbort);
						cleanup();
					};
					waitForProcessEnd(child).then(
						(code) => {
							settle();
							if (signal?.aborted) rejectExec(new Error("aborted"));
							else if (timedOut) rejectExec(new Error(`timeout:${timeout}`));
							else resolveExec({ exitCode: code ?? 1 });
						},
						(err) => {
							settle();
							rejectExec(err);
						},
					);
				}),
		};
	}

	// `!` / `!!` commands typed in the editor take the same script-file path on
	// MSYS bash; other platforms keep pi's default local execution.
	pi.on("user_bash", (_event: any) => {
		try {
			const shellCfg = getShellConfig(getSettingsSafe().shellPath);
			if (!needsScriptFileTransport(shellCfg.shell)) return;
		} catch {
			return;
		}
		return { operations: createScriptFileOperations() } as any;
	});

	// ---------------------------------------------------------------------
	// Shortcut: move running foreground bash command(s) to background
	// ---------------------------------------------------------------------
	pi.registerShortcut(BACKGROUND_SHORTCUT as any, {
		description: "Move running foreground bash command to background",
		handler: async (ctx) => {
			rememberUi(ctx?.ui);
			const calls = [...activeFg].filter((h) => h.isBackgroundable());
			if (calls.length === 0) {
				try {
					ctx?.ui?.notify("No running foreground bash command to move to background.", "info");
				} catch {
					/* ignore */
				}
				return;
			}
			const moved: string[] = [];
			for (const h of calls) {
				const job = h.background();
				if (job) moved.push(job.id);
			}
			if (moved.length > 0) {
				try {
					ctx?.ui?.notify(
						`Moved to background: job ${moved.join(", ")} — you'll be notified when it finishes.`,
						"info",
					);
				} catch {
					/* ignore */
				}
			} else {
				try {
					ctx?.ui?.notify("Could not move the running command to background.", "warning");
				} catch {
					/* ignore */
				}
			}
			updateStatusUi(ctx?.ui);
		},
	});

	// ---------------------------------------------------------------------
	// Session lifecycle
	// ---------------------------------------------------------------------
	pi.on("session_start", async (_event, ctx) => {
		disposed = false;
		rememberUi(ctx.ui);
		currentSessionId = getSessionIdSafe(ctx);
		watched.clear();
		errorScanOffsets.clear();
		stopMonitorTimer();

		// Warn when a second pi is already attached to this session (for example a
		// `pi -r` started in another tab while this session is still open).
		if (currentSessionId) {
			try {
				const lock = sessionLockPath(currentSessionId);
				const other = readLockPid(lock);
				if (other && other !== process.pid && pidAlive(other)) {
					setTimeout(() => {
						if (disposed) return;
						try {
							ctx.ui?.notify(
								`Another pi process (pid ${other}) is already attached to this session. Close one of them: two pis on one session duplicate every run and can leave the input field unresponsive.`,
								"warning",
							);
						} catch {
							/* UI unavailable */
						}
					}, 400);
				}
				try {
					writeFileSync(lock, `${process.pid}\n`, "utf-8");
				} catch {
					/* ignore */
				}
			} catch {
				/* ignore */
			}
		}
		try {
			pruneJobs();
		} catch {
			/* ignore */
		}

		let missed: FinishedItem[] = [];
		try {
			missed = mutateJobs((jobs) => {
				let changed = false;
				const finished: FinishedItem[] = [];
				const sid = currentSessionId;
				for (const j of Object.values(jobs)) {
					const st = refreshJob(jobs, j);
					if (st.changed) changed = true;
					if (st.status === "running") {
						if (sid && j.sessionId === sid) watched.add(j.id);
					} else if (sid && j.sessionId === sid && j.notified === false) {
						finished.push({
							job: { ...j },
							state: {
								status: st.status,
								exitCode: st.exitCode,
								reason: st.reason,
								finishedAt: j.finishedAt,
							},
						});
						j.notified = true;
						changed = true;
					}
				}
				return { changed, value: finished };
			});
		} catch {
			/* ignore */
		}

		updateStatusUi(ctx.ui);
		scheduleMonitor(watched.size > 0 ? 50 : MONITOR_IDLE_MS);
		if (missed.length > 0) {
			const batch: NotificationBatch = { finished: missed, stalled: [], longRunning: [], errors: [] };
			setTimeout(() => {
				if (disposed) return;
				sendNotificationBatch(batch);
			}, 150);
		}
	});

	pi.on("session_shutdown", async (_event, ctx) => {
		disposed = true;
		stopMonitorTimer();
		watched.clear();
		waitSubscriptions.clear();
		try {
			if (currentSessionId) {
				const lock = sessionLockPath(currentSessionId);
				if (readLockPid(lock) === process.pid) rmSync(lock, { force: true });
			}
		} catch {
			/* ignore */
		}
		const ui = ctx.ui ?? lastUi;
		try {
			ui?.setStatus("bg", undefined);
		} catch {
			/* ignore */
		}
		try {
			ui?.setWidget("bg", undefined);
		} catch {
			/* ignore */
		}
		lastFooterUi = undefined;
		lastFooterText = undefined;
		lastWidgetUi = undefined;
		lastWidgetKey = undefined;
	});
}
