# Shared by case.sh and ../linux/tests/run.sh, which run a native program
# and the one from the seed's C. They set work, a directory of their own,
# reference and native, the two programs, input, the standard input, and
# order, which is empty. blame says which part is wrong, if it can.

# limited PROGRAM NAME FAIL. Ten seconds of processor time and 8 MiB of
# output are enough for every case. A signal ends a program that needs more.
limited() {
    # A program that never allocates leaves this empty.
    : > "$work/$2.heap"
    (ulimit -t 10; ulimit -f 16384; ulimit -c 0; HEAP_LOG=$work/$2.heap HEAP_FAIL=$3 exec "$1") > "$work/$2" 2> "$work/$2.err" < "$input"
}

# How a shell reports a signal. No test program uses these statuses.
signal() { [ "$1" -gt 128 ] && [ "$1" -lt 160 ]; }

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
    limited "$native" got "$1" || got=$?
    [ "$want" -eq "$got" ] || { echo "status $got instead of $want$(blame "$1")"; return 1; }
    for part in '' .err .heap; do
        cmp -s "$work/want$part" "$work/got$part" || { [ "$part" = .heap ] && reordered; } || { echo "different ${part:-output}$(blame "$1"): $(cmp "$work/want$part" "$work/got$part" 2>&1 | sed 's,/[^ ]*/,,g')"; return 1; }
    done
    ! signal "$got" || { echo "status $got"; return 1; }
}

# failing: run both again, each time with one allocation that fails.
failing() {
    # The first ones, the last one and one in the middle.
    count=$(grep -c '^take' "$work/got.heap")
    for fail in $(awk -v n="$count" 'BEGIN { for (i = 1; i <= n && i <= 4; i++) print i; if (n > 5) print int(n / 2) + 2; if (n > 4) print n }' | sort -un); do
        same "$fail" || return 1
    done
}
