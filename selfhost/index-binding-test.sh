#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-index-binding.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Index models with local bindings failed (%s)\n' "$1" >&2; exit 1; }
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
fn main() { let x = check::one([85u8, 5, 0]); assert x; }
#file check
pub fn one(a: [u8; 3]) -> bool { a[0] == 85 && a[2] == 0 }
#spec check
pub fn one(a: [u8; 3]) -> bool
    requires a[0] == 85 && a[2] == 0
    ensures result && consumed(a, 0, 3, 0) == 1 && consumed(a, 2, 3, 0) == 0;
spec fn escape_width(c: u8) -> usize { if c == 85 { 10usize } else { 2usize } }
spec fn consumed(data: Seq<u8>, i: int, end: int, q: u8) -> usize {
    if i < 0 || i >= end || end > data.len() {
        0usize
    } else {
        let b = data[i];
        if (b < 32 && b != 9) || b == 127 {
            0usize
        } else if q != 34 || b != 92 {
            1usize
        } else if i + 1 >= end {
            0usize
        } else {
            escape_width(data[i + 1])
        }
    }
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/^            1usize/            0usize/'
trap_bad 's/let b = data\[i\];/let b = data[i + 3];/'
for change in 's/let b = data/let i = data/' \
    's/let b = data/let b = unknown/' \
    's/let b = data\[i\];/let b = data[false];/' \
    's/let b = data\[i\];/let b = data[i]/' \
    's/1usize/true/' \
    's/escape_width(data\[i + 1\])/escape_width(false)/' \
    's/consumed(a, 2, 3, 0)/consumed(a, 2, 3, b)/' \
    's/let b = data/let b = b/'
do
    mutate "$change"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
    [ "$rc" = 1 ] || fail "$change"
    grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Index models with local bindings passed both modes, 2 traps and 8 refusals."
