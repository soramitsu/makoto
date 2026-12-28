#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-typed-model-let.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Typed scalar model bindings failed (%s)\n' "$1" >&2; exit 1; }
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
fn main() {
    let n = check::sample(7);
    assert n == 7;
}
#file check
pub fn sample(n: usize) -> usize { n }
#spec check
spec fn flags(n: usize, mask: u32) -> u32 {
    let first: u32 = if n == 0 { 1 } else { 0 };
    let last: u32 = if n == 7 { 4 } else { 2 };
    mask | first | last
}
spec fn valid(n: usize) -> bool {
    let tag: u8 = if n == 7 { 2 } else { 3 };
    let matches: bool = tag == 2;
    matches
}
pub fn sample(n: usize) -> usize
    requires n == 7
    ensures result == n
    ensures flags(result, 8) == 12
    ensures flags(0, 8) == 11
    ensures valid(n);
example sample(7) admits 7;
example sample(7) forbids 0;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/== 12/== 11/'
trap_bad 's/== 11/== 10/'
trap_bad 's/tag == 2/tag == 3/'
trap_bad 's/mask | first | last/mask | last/'
for change in 's/let first: u32/let first: bool/' \
    's/let first: u32/let first: Unknown/' \
    's/let first: u32/let first: u32 u32/' \
    's/let first: u32/let first: /' \
    's/let first: u32/let first: [u32; 2]/' \
    's/{ 1 } else/{ 1u64 } else/' \
    's/{ 2 } else/{ 256 } else/' \
    's/let matches: bool/let matches: u8/' \
    's/let matches: bool/let tag: bool/' \
    's/let matches: bool/let n: bool/' \
    's/let matches: bool/let mut matches: bool/' \
    's/let tag: u8 =/let tag: u8/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Typed scalar model bindings passed both modes, 4 traps and 12 refusals."
