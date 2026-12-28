#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-clause-arithmetic.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Clause arithmetic failed (%s)\n' "$1" >&2; exit 1; }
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
fn probe(bit: u32, b: u8) -> bool
    ensures result == (if bit > 80 { false } else {
        let offset = bit % 9;
        offset == 0 || ((b >> (8 - offset) as u32) & 1) != 0
    })
{
    if bit > 80 { return false; }
    let offset = bit % 9;
    offset == 0 || ((b >> (8 - offset)) & 1) != 0
}

fn full(n: u64, high: bool) -> bool
    ensures result == (if high {
        let value = n + 1;
        value > u64::MAX
    } else {
        let value = n - 1;
        value < 0
    })
{
    if high { return n == u64::MAX; }
    n == 0
}

fn main() {
    assert probe(0, 0);
    assert probe(1, 128);
    assert probe(8, 1);
    assert !probe(19, 1);
    assert !probe(81, 255);
    assert full(u64::MAX, true);
    assert full(0, false);
    assert !full(1, true);
    assert !full(u64::MAX, false);
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/bit > 80 { false/bit > 80 { true/'
trap_bad 's/offset == 0 || ((b >> (8 - offset) as u32)/offset != 0 || ((b >> (8 - offset) as u32)/'
trap_bad 's/value > u64::MAX/value <= u64::MAX/'
trap_bad 's/value < 0/value >= 0/'
for change in 's/value < 0/missing < 0/' \
    's/let value = n - 1;//' \
    's/let offset = bit % 9;/let bit = bit % 9;/' \
    's/let value = n + 1;/let mut value = n + 1;/' \
    's/let value = n - 1;/let value = n - true;/' \
    's/let value = n + 1;/let value = n + 1; let value = n;/'
do
    mutate "$change"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
    [ "$rc" -eq 1 ] || fail "$change"
    grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Mathematical clause bindings passed both modes, four traps and six refusals."
