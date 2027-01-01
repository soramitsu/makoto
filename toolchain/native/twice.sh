#!/bin/sh
# Test 2 of the contract: the native tools compile themselves.
#   sh twice.sh TOOLS [WORK]
# TOOLS/native, built through C, compiles its own source to O1. The program
# made from O1 compiles the same source to O2. The two objects and the two
# programs have to be identical, and no C compiler sees either.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
[ "$#" -ge 1 ] || { sed -n '2,6s/^# *//p' "$0" >&2; exit 2; }
tools=$1
if [ "$#" -ge 2 ]; then work=$2; mkdir -p "$work"
else
    work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-twice.XXXXXXXX")
    trap 'rm -rf "$work"' EXIT
    trap 'exit 1' HUP INT TERM
fi
sh "$here/build.sh" source > "$work/source"
"$tools/native" < "$work/source" > "$work/O1"
sh "$here/runtime/link.sh" "$work/O1" "$tools/runtime.o" "$work/first"
"$work/first" < "$work/source" > "$work/O2"
cmp "$work/O1" "$work/O2" || { echo 'the native tools write another object for themselves' >&2; exit 1; }
sh "$here/runtime/link.sh" "$work/O2" "$tools/runtime.o" "$work/second"
cmp "$work/first" "$work/second" || { echo 'the two programs differ' >&2; exit 1; }
sh "$here/runtime/verify.sh" "$work/second" "$work/O1" "$tools/runtime.o" > /dev/null
echo "the native tools compile their $(wc -c < "$work/source" | tr -d ' ') bytes of source to the same object of $(wc -c < "$work/O1" | tr -d ' ') bytes twice"
