#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-proof-locals.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'proof-locals check failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    set -- -std=c11 -Werror=return-type -O1
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/test.c" -o "$work/test"
}
mutate() {
    sed "$1" "$work/main.mkt" > "$work/bad.mkt"
    if cmp -s "$work/main.mkt" "$work/bad.mkt"; then fail "$1 absent"; fi
}
trap_bad() {
    mutate "$1"
    build "$checked" "$work/bad.mkt"
    rc=0
    "$work/test" > "$work/out" 2> "$work/err" || rc=$?
    [ "$rc" -eq 101 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod check;
fn main() { let ok = check::sample(4); assert ok; }
#file check
pub fn sample(x: u8) -> bool {
    proof {
        let j = (x as int - 2) / 2;
        assert j == 1;
        let mark = Cell { bytes: [0u8; 2].update(0, x), count: 2 };
        assert mark.bytes[0] == x;
        if x == 4 { let k = j + 2; assert k == 3; }
    }
    proof { let j: u8 = x; assert j == 4; }
    true
}
#spec check
#[derive(Copy)]
struct Cell { bytes: [u8; 2], count: usize }
pub fn sample(x: u8) -> bool requires x == 4 ensures result;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/assert j == 1/assert j == 2/'
trap_bad 's/mark.bytes\[0\] == x/mark.bytes[0] != x/'
trap_bad 's/assert k == 3/assert k == 4/'
trap_bad 's/assert j == 4/assert j == 3/'
for change in 's/let k =/let j =/' \
    's/let j: u8 = x/let j: bool = x/' \
    's/    true/    j == 4/' \
    's/    true/    mark.count == 2/' \
    's/let j =/let x =/' \
    's/let mark =/let mut mark =/' \
    's/let k = j/let k = missing/' \
    's/let j: u8 = x/let j: u8 = k/' \
    's/let j: u8 = x/let j: u8 = check::sample(x)/'
do
    mutate "$change"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
    [ "$rc" = 1 ] || fail "$change"
    grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Proof locals passed both modes, 4 traps and 9 refusals."
