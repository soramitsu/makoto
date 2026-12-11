#!/usr/bin/env bash
# limit.sh SECONDS COMMAND...: run COMMAND, killing it (and failing) after SECONDS.
# The watchdog's sleep is killed with it, so nothing outlives the command (a leftover
# sleep would also hold the caller's output pipe open until the limit).
set -u
limit=$1; shift
"$@" &
child=$!
(
    sleep "$limit" &
    sleeper=$!
    trap 'kill "$sleeper" 2>/dev/null; exit 0' TERM
    wait "$sleeper" && kill -KILL "$child" 2>/dev/null
) &
watchdog=$!
wait "$child"; rc=$?
kill "$watchdog" 2>/dev/null; wait "$watchdog" 2>/dev/null
exit $rc
