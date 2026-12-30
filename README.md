# pi-bg

Background shell jobs for pi. Start a long command, keep talking to pi, get woken when it finishes. Pi sometimes gets stuck in long tool calls, and you lose all cache if it's too long. This lets Pi/models automatically put long running jobs to background, and if they don't do it, the job moves to background after 30 seconds and wakes up the llm.

```
pi install npm:@umarml/pi-bg
```

If you would rather not go through npm:

```
pi install git:github.com/umarmuzammil/pi-bg
```

## What you get

```
bg_run      start a command detached, returns a job id right away
bg_status   state, runtime, idle time and the tail of the output, ids accept prefixes
bg_kill     kill a job, takes the whole process tree with it
bg_waitjob  wait until one or all jobs finish, interruptible with Escape
/bg         list jobs, read output, kill a job, prune finished logs
```

The built in bash tool is wrapped, so a foreground command that turns out to be slow can be promoted to a background job instead of waiting it out, on Ctrl+Shift+B or by itself once a command passes the auto threshold.

A finished job wakes the agent, so you do not poll for it. A job that goes quiet for a long time or runs unusually long also gets reported, which is usually a hung install or a server you forgot about. Persistent jobs such as dev servers can be marked so they stay quiet.

```
> run the test suite
bg_run (test suite) started, id 8kq2

... you keep working on something else ...

[bg] Background job 8kq2 finished (exit 0) in 4m 12s
```

## Settings

Environment variables, set before you start pi.

```
PI_BG_AUTO_MS         promote a foreground command after this long, default 30000, 0 disables
PI_BG_IDLE_WARN_MS    report a job that has produced no output for this long, default 5 minutes, 0 disables
PI_BG_LONG_WARN_MS    report a job that has been running this long, default 2 hours, 0 disables
PI_BG_MAX_LOG_BYTES   cap for each job log, default 10 MB, 0 disables
```

bg_run also takes timeoutMs for a hard kill and idleTimeoutMs for a kill after silence. Both are enforced inside the detached runner rather than by pi, so they still happen if pi exits or you close the terminal.

## Notes

Jobs are plain files under `~/.pi/agent/bg-jobs`, one `.log`, `.status` and `.pid` per job plus a `jobs.json` index. Nothing runs in a database or a daemon.

On Windows, killing a job uses `taskkill /F /T` so child processes go too. Works on Windows, macOS and Linux.

Scope is shell jobs. No delegated agents, no multi model work.

## License

MIT
