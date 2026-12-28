#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-array-pair.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'array-pair check failed (%s)\n' "$1" >&2; exit 1; }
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
type Row = [u64; 4];
fn line(x: u64) -> Row { [x; 4] }
fn make(x: u64) -> (Row, Row) { (line(x), line(x + 1)) }
fn bytes() -> ([u8; 2], [u8; 2]) {
    let a: [u8; 2] = [3,4];
    let b: [u8; 2] = [5,6];
    return (a, b);
}
fn main() {
    let (a, b) = make(9);
    let (c, _) = make(2);
    let (_, d) = bytes();
    assert a[2] == 9;
    assert b[1] == 10;
    assert c[3] == 2;
    assert d[0] == 5;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/b\[1\] == 10/b[1] == 11/'
trap_bad 's/d\[0\] == 5/d[2] == 5/'
for change in 's/(a, b) = make/(a, a) = make/' \
    's/(c, _) = make/(a, _) = make/' \
    's/(c, _) = make(2)/(c, _) = missing(2)/' \
    's/(a, b) = make/(a, b, c) = make/' \
    's/(a, b) = make/(a, b) = line/' \
    's/(line(x), line(x + 1))/(line(x), 7)/' \
    's/(Row, Row)/(Row, [u64; 3])/' \
    's/(Row, Row)/([u64; 3], [u64; 3])/' \
    's/(Row, Row)/(Row, [u32; 4])/' \
    's/let (_, d) = bytes();/let (_, d) = bytes(); d[0] = 0;/' \
    's/let (_, d) = bytes();/{ let (_, d) = bytes(); }/' \
    's/let (c, _) = make(2);/let (c, _) = make(2); let bad = _;/' \
    's/return (a, b)/return (a, b, a)/'
do
    mutate "$change"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
    [ "$rc" = 1 ] || fail "$change"
    grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Array pairs passed both modes, 2 traps and 13 refusals."
