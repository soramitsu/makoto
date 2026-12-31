#!/bin/sh
# usage: run.sh Z3 PROGRAM ARGS... ; run a program of solver_session
# against the Z3 command line. Standard error passes through. Requests
# must not wait in the program's output buffer, hence stdbuf.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
if [ "$#" -lt 2 ]; then
    echo 'usage: run.sh Z3 PROGRAM ARGS...' >&2
    exit 2
fi
z3=$1
shift
dir=$(mktemp -d "${TMPDIR:-/tmp}/solver-session.XXXXXXXX")
solver=''
cleanup() {
    if [ -n "$solver" ]; then kill "$solver" 2>/dev/null || true; fi
    rm -rf "$dir"
}
finished=
trap 'status=$?; cleanup; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
mkfifo "$dir/ask" "$dir/answer"
"$z3" -in <"$dir/ask" >"$dir/answer" &
solver=$!
code=0
stdbuf -o0 "$@" >"$dir/ask" <"$dir/answer" || code=$?
wait "$solver" || true
solver=''
finished=yes
exit "$code"
