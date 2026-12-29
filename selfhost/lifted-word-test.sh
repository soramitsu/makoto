#!/bin/sh
# Test widened word arithmetic against the unbounded paths on the same
# operands. Each false sign, boundary or progress assertion must trap.
set -eu
test "$#" -ge 1
ulimit -c 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-lifted.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/ok" <<'MKT'
fn inspect(a: u64, b: u64, x: i64, y: i64, wide: u128) {
    proof {
        assert a + b == (a as int) + (b as int);
        assert a + b > a;
        assert a - b < 0;
        assert a - b == (a as int) - (b as int);
        assert x - y < x;
        assert x - y == (x as int) - (y as int);
        assert x + x < x;
        assert x + x == (x as int) + (x as int);
        assert x - b == (x as int) - (b as int);
        assert wide + wide > wide;
        assert wide + wide - wide == wide;
        assert (x - b) * (x - b) > wide;
    }
}
fn main() {
    inspect(1u64, u64::MAX, i64::MIN, i64::MAX, u128::MAX);
    let mut n: usize = 0;
    let stop: usize = 3;
    while n < stop decreases stop - n {
        n += 1;
    }
    assert n == 3;
}
MKT
compile() {
    "$tool" < "$tmp/input" > "$tmp/program.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/program.c" -o "$tmp/program"
}
for tool do
    cp "$tmp/ok" "$tmp/input"
    compile
    "$tmp/program"
    for edit in 's/a + b > a/a + b == a/' 's/a - b < 0/a - b >= 0/' \
        's/x - y < x/x - y >= x/' 's/x + x < x/x + x >= x/' \
        's/wide + wide > wide/wide + wide <= wide/' 's/decreases stop - n/decreases n - stop/'; do
        sed "$edit" "$tmp/ok" > "$tmp/input"
        if cmp -s "$tmp/input" "$tmp/ok"; then exit 1; fi
        compile
        rc=0
        "$tmp/program" > "$tmp/out" 2> "$tmp/err" || rc=$?
        test "$rc" = 101
        grep -q 'Makoto runtime check failed' "$tmp/err"
    done
done
echo 'Word sums, differences, nested unbounded operations and six false controls passed.'
