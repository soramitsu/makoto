#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-model-field-equal.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Model call and field comparisons failed (%s)\n' "$1" >&2; exit 1; }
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
struct Pair {
    tag: [u8; 2],
    other: [u8; 2],
}
spec fn tag_values() -> [u8; 2] { [7u8, 8u8] }
spec fn correct(p: Pair) -> bool {
    tag_values() == p.tag && tag_values() != p.other
}
pub fn sample(n: usize) -> usize
    requires n == 7
    ensures result == n
    ensures correct(Pair { tag: [7u8, 8u8], other: [7u8, 9u8] });
example sample(7) admits 7;
example sample(7) forbids 0;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/== p.tag/!= p.tag/'
trap_bad 's/!= p.other/== p.other/'
trap_bad 's/7u8, 9u8/7u8, 8u8/'
for change in 's/== p.tag/< p.tag/' \
    's/== p.tag/== p.other[0]/' \
    's/== p.tag/== p.missing/' \
    's/== p.tag/== p.tag.no/' \
    's/== p.tag/== missing.tag/' \
    's/other: \[u8; 2\]/other: [u8; 1]/;s/other: \[7u8, 9u8\]/other: [7u8]/' \
    's/tag_values() ==/tag_values(1) ==/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Model call and field comparisons passed both modes, 3 traps and 7 refusals."
