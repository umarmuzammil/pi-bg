# Changelog

## [1.0.0]

- bg_run, bg_status, bg_kill and bg_waitjob tools for detached shell jobs
- the built in bash tool is wrapped, Ctrl+Shift+B promotes a running command into a job
- a foreground command that passes the auto threshold moves to the background on its own
- finished jobs wake the agent, quiet jobs and unusually long jobs get reported
- timeoutMs and idleTimeoutMs enforced inside the detached runner, so they hold even if pi exits
- job logs capped at 10 MB by default, /bg prune cleans up finished jobs
