#!/bin/sh
# On Linux: run the programs of make.sh, each with its reference, and print
# one line for each, as ../../tests/case.sh does.
#   sh run.sh COMPARE DIRECTORY...
# COMPARE is ../../tests/compare.sh. The guest needs a shell, awk and the
# usual small tools, and no compiler.
compare=$1
shift
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-linux-run.XXXXXXXX") || exit 2
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
. "$compare"
blame() { [ "$1" -eq 0 ] || echo " when allocation $1 fails"; }

check() {
    same 0 || return 1
    summary="$(wc -c < "$work/got" | tr -d ' ') bytes, status $got"
    failing || return 1
    echo "$summary, $count allocations$order"
}

for directory do
    native=$directory/native reference=$directory/reference input=$directory/input order=
    if check > "$work/verdict" 2>&1; then echo "ok run $(basename "$directory") $(cat "$work/verdict")"; else echo "FAIL run $(basename "$directory") $(tr '\n' ' ' < "$work/verdict")"; fi
done
