#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-scalar-pair.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Scalar pair bindings failed (%s)\n' "$1" >&2; exit 1; }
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
fn advance(x: u64) -> (u64, bool)
    ensures result.0 == x +% 1u64
    ensures result.1 == (x == u64::MAX)
{
    (x +% 1, x == u64::MAX)
}
fn tick(count: &mut [u8]) -> (u8, u8) { (3, 2) }
fn current(count: &[u8]) -> (u8, u8)
    requires count.len() == 1
    ensures result.0 == count[0] && result.1 == 2
{ (count[0], 2) }
fn main() {
    let (value, wrapped) = advance(10);
    assert value == 11 && !wrapped;
    let (_, at_max) = advance(u64::MAX);
    assert at_max;
    let (one, _) = advance(0);
    assert one == 1;
    let mut counts = [0u8; 1];
    for i in 0usize..3usize
        invariant i > 0 ==> counts[0] as int == i as int - 1
    {
        counts[0] = i as u8;
        let (n, tag) = current(&counts);
        assert n == counts[0] && tag == 2;
    }
    assert counts[0] == 2;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/value == 11/value == 12/'
trap_bad 's/assert at_max;/assert !at_max;/'
trap_bad 's/tag == 2/tag == 3/'
for change in 's/value, wrapped/value, value/' \
    's/(_, at_max)/(value, at_max)/' \
    's/(one, _)/(one, at_max)/' \
    's/(one, _)/(mut one, _)/' \
    's/assert one == 1;/one = 4;/' \
    's/assert one == 1;/let v = _;/' \
    's/assert one == 1;/assert one;/' \
    's/assert at_max;/assert at_max == 3;/' \
    's/assert counts\[0\] == 2;/assert n == 3;/' \
    's/advance(10)/advance(10).0/' \
    's/advance(10)/advance(true)/' \
    's/advance(10)/unknown(10)/' \
    's/(n, tag)/(n, tag, extra)/' \
    's/current(\&counts)/tick(\&mut counts)/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Scalar pair bindings passed both modes, 3 traps and 14 refusals."
