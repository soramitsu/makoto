#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-loan-copy.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Array loan copies check failed (%s)\n' "$1" >&2; exit 1; }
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
fn snapshot(source: &[u64; 3]) -> u64 {
    let mut words = source;
    words[1] = 77;
    assert source[1] == 1;
    return words[1];
}
fn frozen(source: &mut [u16; 2]) {
    let halves = source;
    source[0] = 17;
    assert halves[0] == 2;
}
fn octet(source: &[u8; 1]) {
    let mut bytes = source;
    bytes[0] = 90;
    assert source[0] == 12;
}
fn digits(source: &mut [u32; 2]) {
    let mut digits = source;
    source[1] = 3;
    digits[0] = 8;
    assert digits[1] == 7 && source[0] == 7;
}
fn offsets(source: &[usize; 2]) {
    let mut positions = source;
    positions[0] = 4;
    assert source[0] == 1;
}
fn main() {
    let state = [1u64; 3];
    let mut small = [2u16; 2];
    let first = [12u8; 1];
    let mut wide = [7u32; 2];
    let starts = [1usize; 2];
    assert snapshot(&state) == 77;
    frozen(&mut small);
    assert small[0] == 17;
    octet(&first);
    digits(&mut wide);
    offsets(&starts);
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
    for edit in 's/u64; 3\])/u64])/' 's/u16; 2\])/u16])/' 's/u8; 1\])/u8])/' \
        's/u32; 2\])/u32])/' 's/usize; 2\])/usize])/' \
        's/let mut words =/let mut words: [u64; 2] =/' 's/let mut words =/let mut words: [u32; 3] =/' \
        's/let mut bytes =/let bytes =/' 's/let state = \[1u64; 3/let state = [1u64; 4/'
    do
        mutate "$edit"
        rc=0
        "$tool" < "$work/bad.mkt" > "$work/bad.c" 2> "$work/err" || rc=$?
        [ "$rc" -eq 1 ] || fail "$edit"
    done
done
trap_bad 's/words\[1\] = 77/words[3] = 77/'
echo 'Five fixed array copies, an out-of-range write and nine refusals passed.'

