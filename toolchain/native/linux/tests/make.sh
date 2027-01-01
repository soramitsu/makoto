#!/bin/sh
# Build test programs for Linux and compare their objects with those for
# macOS. Print one line for each: "made KIND NAME", "skip KIND NAME" or
# "FAIL KIND NAME ...".
#   sh make.sh KIND SEED TOOLS SYSROOT OUTPUT FILE...
# TOOLS has flow, arm64, arm64-linux, native-linux, same, runtime.o and
# heap.o, the last two for Linux. KIND is one of ../../tests/case.sh. For
# run and generated, OUTPUT/NAME gets the program native and reference, the
# seed's C, both for run.sh. For taken only the objects are compared.
kind=$1 seed=$2 tools=$3 made=$5
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
. "$here/common.sh"
sysroot "$4"
shift 5
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-linux-make.XXXXXXXX") || exit 2
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

make() {
    status=0
    "$tools/flow" < "$file" > "$work/flow" 2> "$work/log" || status=$?
    if [ "$status" -ne 0 ]; then
        # tests/case.sh checks refusals. They do not depend on the target.
        if [ "$kind" = taken ] || ! "$seed" < "$file" > /dev/null 2>&1; then verb=skip; return 0; fi
        echo "status $status: $(cat "$work/log")"
        return 1
    fi
    "$tools/arm64" < "$work/flow" > "$work/macho" 2> "$work/log" || { echo "macOS: $(cat "$work/log")"; return 1; }
    "$tools/arm64-linux" < "$work/flow" > "$work/program.o" 2> "$work/log" || { echo "Linux: $(cat "$work/log")"; return 1; }
    "$tools/same" "$work/macho" "$work/program.o" || return 1
    "$tools/native-linux" < "$file" 2>&1 | cmp - "$work/program.o" || { echo 'the merged tool writes another object'; return 1; }
    [ "$kind" != taken ] || return 0
    "$seed" < "$file" > "$work/seed.c" 2> /dev/null || { verb=skip; return 0; }
    mkdir -p "$made/$program"
    join "$made/$program/native" "$work/program.o" "$tools/runtime.o" "$tools/heap.o" 2> "$work/log" || { echo "link: $(cat "$work/log")"; return 1; }
    compile -O1 -w -fno-builtin-realloc -fno-builtin-free "$work/seed.c" -o "$work/seed.o" || { echo 'the C does not compile'; return 1; }
    join "$made/$program/reference" "$work/seed.o" "$tools/heap.o" 2> "$work/log" || { echo "link: $(cat "$work/log")"; return 1; }
    if [ -f "$file.input" ]; then cp "$file.input" "$made/$program/input"; else : > "$made/$program/input"; fi
}

for file do
    # common.sh has the variables name and output.
    program=$(basename "$file") verb=made
    if make > "$work/verdict" 2>&1; then echo "$verb $kind $program $(cat "$work/verdict")"; else verdict=$(cat "$work/verdict"); echo "FAIL $kind $program $(echo "$verdict" | tr '\n' ' ')"; fi
done
