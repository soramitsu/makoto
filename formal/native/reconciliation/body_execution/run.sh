#!/bin/sh
# Run body_execution against a Z3 process on its standard streams and print
# the result. The program writes the result to a file because its standard
# output carries the queries.
set -eu
# bash clears set -e in command substitutions unless it runs in POSIX mode.
[ -z "${BASH_VERSION:-}" ] || set -o posix
if [ "$#" -lt 3 ] || [ "$#" -gt 4 ]; then
    echo "usage: run.sh EXECUTABLE MODE JOBS [ROUTINES]" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
names=$here/../decode_programs
work=$(mktemp -d "${TMPDIR:-/tmp}/body-execution.XXXXXXXX")
solver=
# sh can end with status 0 at an unset variable. Only a complete run
# sets the marker.
finished=
trap 'status=$?; [ -z "$solver" ] || kill "$solver" 2>/dev/null || :; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
mkfifo "$work/ask" "$work/answer"
"${Z3:-z3}" -in < "$work/ask" > "$work/answer" &
solver=$!
status=0
stdbuf -o0 "$1" "$2" "$work/result" "$names/enums.json" "${4:-$names/targets.json}" "$3" \
    > "$work/ask" < "$work/answer" || status=$?
wait "$solver" || :
solver=
if [ "$status" != 0 ]; then exit "$status"; fi
if [ ! -s "$work/result" ]; then
    echo "invalid input of $(basename "$1") $2" >&2
    exit 1
fi
cat "$work/result"
finished=yes
