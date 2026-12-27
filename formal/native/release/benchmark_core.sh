#!/bin/sh
# Reconstruct both propositions, then bind the public encoder and build log.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
usage() {
    echo "usage: $0 IMAGE LIBRARY_CORE BENCHMARK_CORE LOG_OR_--no-log OUTPUT [--kamotsu PATH]"
    exit "$1"
}
case ${1:-} in -h|--help) usage 0 ;; esac
[ "$#" -ge 5 ] || usage 2 >&2
image=$1 core=$2 program=$3 log=$4 output=$5
shift 5
kamotsu=${KAMOTSU:-kamotsu}
if [ "$#" -ne 0 ]; then
    [ "$#" -eq 2 ] && [ "$1" = --kamotsu ] && [ -n "$2" ] || usage 2 >&2
    kamotsu=$2
fi
. "$here/encoder/drive.sh"
cp "$program" "$tmp/program"
mode=encoder
set --
if [ "$log" != --no-log ]; then
    cp "$log" "$tmp/log"
    mode=program
    set -- "$tmp/log"
fi
engine obligation "$tmp/program.info" "$tmp/program" "$tmp/program.goal"
engine obligation "$tmp/library.info" "$tmp/library" "$tmp/library.goal"
publish "$mode" "$tmp/image" "$tmp/library" "$tmp/program" \
    "$tmp/program.goal" "$tmp/program.info" "$tmp/library.goal" "$tmp/library.info" "$@"
sed -n 's/.*"benchmark_core":"\([^"]*\)".*/\1/p' "$output"
