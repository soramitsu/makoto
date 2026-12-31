#!/bin/sh
# Read the Arm translation registers from Sail and from generated C.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: register_projection.sh project V8_BASE_SAIL IMPDEFS_SAIL MODEL_C SAIL_LIB >registers.json'
    echo '       register_projection.sh witness registers.json context.json >RegisterTables.lean'
    echo '       register_projection.sh trials parts.json edits.json >outcomes.json'
}
case ${1:-} in
    -h|--help) usage; exit 0 ;;
    project) count=5 ;;
    witness|trials) count=3 ;;
    *) usage >&2; exit 2 ;;
esac
if [ "$#" != "$count" ]; then usage >&2; exit 2; fi
. "$here/proof_host.sh"
proof_start
# With a trap, /bin/sh of macOS ends with status 0 after an unset variable or
# a syntax error. Only a run that reached its end counts.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT

# Both template files have to be the reviewed ones in every command, also
# in one that reads only the other file.
modes=aafbca4ffdd526a232f09b7a9678103460eee8e1aa16831bed6648c3181930b8
library=0dbeeb86705461f8609184cc039eb897d3c992b13619cfa15570968aa292b209
proof_call "$work/data/modes.json" proof_archive read "$here/register_paths/modes.json" 1048576 "$modes"
proof_call "$work/data/library.json" proof_archive read "$here/register_paths/library.json" 1048576 "$library"

# Ask the path checker about each group of mode functions. Null stands for
# its refusal. Any other failure ends the run. The checker gives the same
# reason for a file that it cannot read, so both have to be there.
answer() {
    proof_reader register_paths
    printf '[' >"$work/tmp/answers"
    between=
    while read -r form group; do
        printf '%s' "$group" >"$work/tmp/group" || exit 1
        if [ ! -s "$work/tmp/group" ] || [ ! -s "$work/data/modes.json" ]; then
            proof_die 'missing input of the register path checker'
        fi
        code=0
        "$reader" "$form" "$work/data/modes.json" "$work/tmp/group" \
            >"$work/tmp/answer" 2>"$work/tmp/refusal" || code=$?
        printf '%s' "$between" >>"$work/tmp/answers"
        between=,
        if [ "$code" = 0 ] && [ -s "$work/tmp/answer" ]; then
            cat "$work/tmp/answer" >>"$work/tmp/answers"
        elif [ "$code" = 1 ] && grep -Fxq 'invalid Arm register path' "$work/tmp/refusal"; then
            printf null >>"$work/tmp/answers"
        else
            proof_die 'the register path checker failed'
        fi
    done <"$1"
    printf ']' >>"$work/tmp/answers"
}

case $1 in
project)
    proof_call "$work/tmp/spans" compiler_views index "$4"
    proof_call "$work/tmp/parts" register_tables parts "$2" "$3" "$4" "$work/tmp/spans"
    proof_call "$work/tmp/modes" register_tables modes "$work/tmp/parts"
    answer "$work/tmp/modes"
    proof_call "$work/tmp/runtime" register_paths project "$work/data/library.json" \
        "$5/sail.c" "$5/sail_failure.c" "$5/sail.h"
    proof_call "$work/tmp/out" register_tables project "$work/tmp/parts" "$work/tmp/answers" "$work/tmp/runtime"
    ;;
witness)
    proof_call "$work/tmp/runtime" register_tables runtime "$2"
    proof_call "$work/tmp/verified" register_paths verify "$work/data/library.json" "$work/tmp/runtime"
    proof_call "$work/tmp/out" register_tables witness "$2" "$3"
    ;;
trials)
    proof_call "$work/tmp/modes" register_tables trial-modes "$2" "$3"
    answer "$work/tmp/modes"
    proof_call "$work/tmp/out" register_tables trials "$2" "$work/tmp/answers" "$3"
    ;;
esac
cat "$work/tmp/out"
finished=yes
