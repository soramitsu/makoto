#!/usr/bin/env bash
# limit.sh SECONDS COMMAND...: run COMMAND, killing it (and failing) after SECONDS.
set -u
limit=$1; shift
"$@" &
child=$!
( sleep "$limit"; kill -KILL "$child" 2>/dev/null ) &
watchdog=$!
wait "$child"; rc=$?
kill "$watchdog" 2>/dev/null; wait "$watchdog" 2>/dev/null
exit $rc
