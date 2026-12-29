#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-call-index.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Returned array indexing failed (%s)\n' "$1" >&2; exit 1; }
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
mod sample;
fn main() {
    let a = sample::read(1);
    assert a == 23;
}
#file sample
type Row = [u64; 2];
fn words(x: u64) -> Row ensures result[0] == 7 && result[1] == x { [7, x] }
fn label() -> [u8; 2] ensures result == TAG { [3, 4] }
fn tick(values: &mut [u8]) -> [u16; 1]
    requires values.len() == 1
    ensures result[0] == 1 && values[0] == 1
{
    values[0] = 1;
    [values[0] as u16]
}
pub fn read(i: usize) -> u64 {
    let mut state = [0u8; 1];
    let result_row = tick(&mut state);
    let n = result_row[0];
    assert n == 1 && state[0] == 1;
    let key = label();
    let code = label()[1];
    assert code == 4;
    assert key[0] == 3 by { assert key == TAG; };
    let bit: u64 = words(13)[1] & 1u64;
    let observed = words(7)[i];
    if i == 0 { assert observed == 7; } else { assert observed == 7; }
    let left = words(17)[0];
    let right = words(15)[1];
    left + right + bit
}
#spec sample
const TAG: [u8; 2] = [3, 4];
pub fn read(i: usize) -> u64
    requires i < 2
    ensures result == 23;
example read(0) admits 23;
example read(1) forbids 0;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/words(7)\[i\]/words(7)[i + 1]/'
trap_bad 's/words(17)\[0\]/words(17)[2]/'
trap_bad 's/assert key == TAG/assert key != TAG/'
trap_bad 's/let code = label()\[1\];/let code = label()[2];/'
trap_bad 's/words(15)/words(16)/'
for change in 's/words(7)\[i\]/words(7)[true]/' \
    's/words(17)\[0\]/words(17)[0,1]/' \
    's/words(15)\[1\]/words(15)[0..1]/' \
    's/words(15)\[1\]/words(15)[0][1]/' \
    's/words(15)\[1\]/words(true)[0]/' \
    's/let bit: u64/let bit: u16/' \
    's/let code = label/let code: u16 = label/' \
    's/words(17)\[0\]/missing(17)[0]/' \
    's/tick(\&mut state)/tick(\&state)/' \
    's/\[u8; 2\] = \[3, 4\]/[u8; 1] = [3]/' \
    's/assert key == TAG/assert key < TAG/' \
    's/let left = words(17)\[0\];/words(17)[0] = 7; let left = 7u64;/' \
    's/let n = result_row\[0\];/let n = tick(\&mut state)[0];/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Returned array indexing passed both modes, 5 traps and 13 refusals."
