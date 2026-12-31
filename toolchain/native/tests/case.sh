#!/bin/sh
# Run test cases and print one line for each: "ok KIND NAME" or
# "FAIL KIND NAME ...".
#   sh case.sh KIND SEED TOOLS REFERENCES FILE...
# run: the native program and the seed's C agree on standard output,
# standard error, exit status and every allocation and release. Programs
# that allocate run again with an allocation that fails. The C written from
# Core is that of the seed, if TOOLS has the Core compiler. FILE.input is
# the standard input, if it exists.
# Native code releases what a match takes out of an option at the end of the
# arm, and the seed's C at the end of the scope. So another order of the
# releases alone is accepted, and the line for the case says so. heap.c
# overwrites released memory, so a use after an early release still shows.
# generated: the same, but a program that the seed refuses is left out.
# refused: the file starts with the expected reason, which may be empty.
# taken: the lowering and the backend take what the Core compiler takes, and
# refuse the rest in the same way.
# REFERENCES keeps the seed's executables for another set of tools.
kind=$1 seed=$2 tools=$3 references=$4
shift 4
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-native-case.XXXXXXXX") || exit 2
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

# limited PROGRAM NAME FAIL. Ten seconds of processor time and 8 MiB of
# output are enough for every case. A signal ends a program that needs more.
limited() {
    # A program that never allocates leaves this empty.
    : > "$work/$2.heap"
    (ulimit -t 10; ulimit -f 16384; ulimit -c 0; HEAP_LOG=$work/$2.heap HEAP_FAIL=$3 exec "$1") > "$work/$2" 2> "$work/$2.err" < "$input"
}

# How a shell reports a signal. No test program uses these statuses.
signal() { [ "$1" -gt 128 ] && [ "$1" -lt 160 ]; }

# A refusal has status 1, one line on standard error and no output.
refusal() { [ "$1" -eq 1 ] && [ ! -s "$work/flow" ] && [ "$(wc -l < "$work/flow.err")" -eq 1 ] && grep -q '^native: byte [0-9]*: .' "$work/flow.err"; }

# The same allocations one by one, and the same blocks released in any order.
reordered() {
    for file in want got; do
        { grep -v '^give' "$work/$file.heap"; grep '^give' "$work/$file.heap" | sort; } > "$work/$file.sorted"
    done
    cmp -s "$work/want.sorted" "$work/got.sorted" && order=', released in another order'
}

# same FAIL: both programs do the same.
same() {
    want=0 got=0
    limited "$reference" want "$1" || want=$?
    limited "$work/native" got "$1" || got=$?
    [ "$want" -eq "$got" ] || { echo "status $got instead of $want$(blame "$1")"; return 1; }
    for part in '' .err .heap; do
        cmp -s "$work/want$part" "$work/got$part" || { [ "$part" = .heap ] && reordered; } || { echo "different ${part:-output}$(blame "$1"): $(cmp "$work/want$part" "$work/got$part" 2>&1 | sed 's,/[^ ]*/,,g')"; return 1; }
    done
    ! signal "$got" || { echo "status $got"; return 1; }
}

# Which half is wrong, by a second translation of the Flow program.
blame() {
    [ "$1" -eq 0 ] || echo " when allocation $1 fails"
    sh "$here/flowc.sh" "$work/flow" "$work/second" "$here/../runtime/runtime.c" -O1 "$tools/heap.o" 2> /dev/null || { echo ' (Flow does not translate to C)'; return; }
    other=0
    limited "$work/second" other "$1" || other=$?
    for file in want other; do sort "$work/$file.heap" > "$work/$file.sorted"; done
    if [ "$other" -eq "$want" ] && cmp -s "$work/want" "$work/other" && cmp -s "$work/want.err" "$work/other.err" && cmp -s "$work/want.sorted" "$work/other.sorted"; then echo ' (by the backend)'; else echo ' (by the lowering)'; fi
}

check() {
    if [ "$kind" = refused ]; then
        sed 1d "$file" > "$work/source"
        reason=$(sed -n 1p "$file")
        status=0
        "$tools/flow" < "$work/source" > "$work/flow" 2> "$work/flow.err" || status=$?
        refusal "$status" || { echo "status $status: $(cat "$work/flow.err")"; return 1; }
        [ -z "$reason" ] || grep -q ": $reason\$" "$work/flow.err" || { echo "another reason: $(cat "$work/flow.err")"; return 1; }
        return 0
    fi
    if [ "$kind" = taken ]; then
        core=0 status=0
        "$tools/core" < "$file" > /dev/null 2> "$work/core.err" || core=$?
        "$tools/flow" < "$file" > "$work/flow" 2> "$work/flow.err" || status=$?
        [ "$status" -eq "$core" ] || { echo "status $status and not $core: $(cat "$work/flow.err")"; return 1; }
        if [ "$status" -ne 0 ]; then
            refusal "$status" || { echo "status $status: $(cat "$work/flow.err")"; return 1; }
            [ "$(sed 's/^native//' "$work/flow.err")" = "$(sed 's/^core//' "$work/core.err")" ] || { echo "another reason: $(cat "$work/flow.err")"; return 1; }
            verb=skip
            return 0
        fi
        "$tools/arm64" < "$work/flow" > "$work/program.o" 2> "$work/arm64.err" || { echo "backend: $(cat "$work/arm64.err")"; return 1; }
        return 0
    fi
    input=/dev/null order=
    [ ! -f "$file.input" ] || input=$file.input
    if [ "$kind" = generated ] && ! "$seed" < "$file" > /dev/null 2>&1; then verb=skip; return 0; fi
    status=0
    "$tools/flow" < "$file" > "$work/flow" 2> "$work/flow.err" || status=$?
    [ "$status" -eq 0 ] || { echo "status $status: $(cat "$work/flow.err")"; return 1; }
    # Whatever the lowering writes, the backend has to accept.
    "$tools/arm64" < "$work/flow" > "$work/program.o" 2> "$work/arm64.err" || { echo "backend: $(cat "$work/arm64.err")"; return 1; }
    if [ -x "$tools/native" ]; then
        "$tools/native" < "$file" 2>&1 | cmp - "$work/program.o" || { echo 'the merged tool writes another object'; return 1; }
    fi
    cc "$work/program.o" "$tools/runtime.o" "$tools/heap.o" -o "$work/native" 2> "$work/link" || { echo "link: $(cat "$work/link")"; return 1; }
    reference=$references/$name
    if [ ! -f "$reference" ]; then
        "$seed" < "$file" > "$work/seed.c" 2> /dev/null || { echo 'the seed refuses it'; return 1; }
        if [ -x "$tools/core" ]; then
            "$tools/core" < "$file" 2>&1 | cmp -s - "$work/seed.c" || { echo 'the C from Core is not that of the seed'; return 1; }
        fi
        cc -std=c11 -O1 -w -fno-builtin-realloc -fno-builtin-free "$work/seed.c" "$tools/heap.o" -o "$work/seed" || { echo 'the C does not compile'; return 1; }
        mv "$work/seed" "$reference"
    fi
    same 0 || return 1
    summary="$(wc -c < "$work/got" | tr -d ' ') bytes, status $got"
    # Fail the first allocations, the last one and one in the middle.
    count=$(grep -c '^take' "$work/got.heap")
    for fail in $(awk -v n="$count" 'BEGIN { for (i = 1; i <= n && i <= 4; i++) print i; if (n > 5) print int(n / 2) + 2; if (n > 4) print n }' | sort -un); do
        same "$fail" || return 1
    done
    echo "$summary, $count allocations$order"
}

for file do
    case $file in *.input) continue ;; esac
    name=$(basename "$file") verb=ok
    if check > "$work/verdict" 2>&1; then echo "$verb $kind $name $(cat "$work/verdict")"; else verdict=$(cat "$work/verdict");  echo "FAIL $kind $name $(echo "$verdict" | tr '\n' ' ')"; fi
done
