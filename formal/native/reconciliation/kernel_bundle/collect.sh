#!/bin/sh
# Run an already staged plan. Keep worker status separate from progress.
# The native report reader also checks the entire completion list against
# the source set. A zero count suppresses progress for nested replays.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tools=$2 jobs=$3 stack=$4 total=$5
cd "$1"
mkfifo events
trap 'rm -f events' EXIT
trap 'exit 1' HUP INT TERM
(
    n=0
    while IFS= read -r name; do
        n=$((n+1))
        printf '%s\n' "$name" >>complete
        if test "$total" -gt 0 && { test "$((n%25))" -eq 0 || test "$n" -eq "$total"; }; then
            echo "Replayed $n/$total modules through $name."
        fi
    done <events
) &
reader=$!
status=0
sh "$here/replay.sh" "$tools" "$jobs" "$stack" >events || status=$?
wait "$reader"
test "$status" = 0 || { echo 'incomplete kernel replay' >&2; exit 1; }
