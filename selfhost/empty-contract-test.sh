#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-empty-contract.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Empty scalar contract failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    set -- -std=c11 -Werror=return-type -O1 -DMAKOTO_TEST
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
    build "$tool" "$work/bad.mkt"
    rc=0
    "$work/test" > "$work/out" 2> "$work/err" || rc=$?
    [ "$rc" -eq 101 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod words;
fn main() {}
#file words
fn unconstrained(x: u64, y: u64) -> u64 { x & y }
example unconstrained(u64::MAX, u64::MAX) == 18446744073709551614;
example unconstrained(0, 0) admits 1;
fn allow(x: u8) -> bool
    requires x > 2
{
    x == 4
}
example allow(3) admits true;
example allow(4) == false;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    [ "$(grep -c '^m_bool admitted=1;' "$work/test.c")" -eq 4 ] || fail 'proposal count'
    "$work/test"
    trap_bad 's/allow(3)/allow(2)/'
    for change in 's/admits true/forbids true/' \
        's/== false/!= false/' \
        's/== false/== 1/' \
        's/allow(3)/allow(false)/' \
        's/allow(4)/allow(256)/' \
        's/allow(4)/allow(x)/' \
        's/allow(3) admits true/allow(3)/' \
        's/admits 1;/admits 1u8;/' \
        's/admits 1;/admits y;/' \
        's/admits true;/admits true false;/' \
        's/u64::MAX, u64::MAX/u64::MAX/'
    do
        mutate "$change"
        rc=0
        "$tool" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" -eq 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
    done
done
echo "Empty scalar contracts passed both modes, four proposals, one trap and 11 refusals."
