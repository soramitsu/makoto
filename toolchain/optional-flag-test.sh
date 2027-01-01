#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-optional-flag.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Boolean option models failed (%s)\n' "$1" >&2; exit 1; }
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
mod flags;
fn main() {
    let a = flags::flag(0);
    let b = flags::flag(1);
    let c = flags::flag(2);
    assert a == Some(false);
    assert b == Some(true);
    assert c == None;
}
#file flags
pub fn flag(n: u8) -> Option<bool> {
    if n == 0 { return Some(false); }
    if n == 1 { return Some(true); }
    None
}
#spec flags
spec fn decode(n: u8) -> Option<bool> {
    if n == 0 { Some(false) } else if n == 1 { Some(true) } else { None }
}
pub fn flag(n: u8) -> Option<bool> ensures result == decode(n);
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/return Some(false)/return Some(true)/'
trap_bad 's/return Some(true)/return Some(false)/'
trap_bad 's/^    None/    Some(false)/'
for change in 's/spec fn decode(n: u8) -> Option<bool>/spec fn decode(n: u8) -> Option<Unknown>/' \
    's/else { None }/else { 0u8 }/' \
    's/else { None }/else { Some(1u8) }/' \
    's/1 { Some(true)/1 { Some(missing)/' \
    's/== decode(n)/== decode()/' \
    's/== decode(n)/== decode(true)/' \
    's/== decode(n)/== decode(n, n)/' \
    's/== decode(n)/== decode(n) + 1/'
do
    mutate "$change"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
    [ "$rc" = 1 ] || fail "$change"
    grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Boolean option models passed both modes, 3 traps and 8 refusals."
