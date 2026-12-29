#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-qualified-assert.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Qualified model calls in assertions failed (%s)\n' "$1" >&2; exit 1; }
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
mod small;
mod biguint;
fn main() { let v = small::count(); assert v == 3; }
#file small
struct Quantity { magnitude: [u8; 3] }
pub fn count() -> usize {
    let q = Quantity { magnitude: [7u8; 3] };
    let n: usize = 3;
    assert n == biguint::width(q.magnitude, 3);
    n
}
#file biguint
pub fn one() -> bool { true }
#spec small
pub fn count() -> usize ensures result == 3;
#spec biguint
pub fn one() -> bool ensures result;
pub spec fn width(value: Seq<u8>, n: int) -> int
    requires 0 <= n
    decreases n
{
    if n == 0 || n > value.len() { 0 } else if value[n - 1] != 0 { n } else { width(value, n - 1) }
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/q.magnitude, 3/q.magnitude, 2/'
trap_bad 's/7u8; 3/0u8; 3/'
for change in 's/pub spec fn width/spec fn width/' \
    's/biguint::width/absent::width/' \
    's/biguint::width/biguint::absent/' \
    's/q.magnitude, 3/q.absent, 3/' \
    's/q.magnitude, 3/q.magnitude, true/' \
    's/q.magnitude, 3/q.magnitude/' \
    's/q.magnitude, 3/q.magnitude, 3, 3/' \
    's/let n: usize = 3;/let n: usize = biguint::width(q.magnitude, 3);/'
do
    mutate "$change"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
    [ "$rc" = 1 ] || fail "$change"
    grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Qualified model calls in assertions passed both modes, 2 traps and 8 refusals."
