#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-proof-repeat.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Repeated arrays in proof assertions failed (%s)\n' "$1" >&2; exit 1; }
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
fn main() { let ok = check::sample(3); assert ok; }
#file check
pub fn sample(n: u8) -> bool {
    proof {
        assert same([3u8; 4], n);
        confirm(n);
    }
    true
}
#spec check
pub fn sample(n: u8) -> bool requires n == 3 ensures result;
spec fn same(a: Seq<u8>, n: u8) -> bool { a.len() == 4 && a[3] == n }
#proof check
lemma confirm(n: u8)
    requires n == 3
    ensures same([3u8; 4], n)
{
    assert same([3u8; 4], n);
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/3u8; 4/4u8; 4/g'
trap_bad 's/3u8; 4/3u8; 5/g'
for change in 's/3u8; 4/3u8; missing/g' \
    's/3u8; 4/false; 4/g' \
    's/3u8; 4/3u8; 4; 4/g' \
    's/3u8; 4/3u8 4/g' \
    's/3u8; 4/3u8; 4/g;s/4], n);/4], n, n);/g' \
    's/4], n);/4], n)/g' \
    's/4], n);/4], n) by missing;/g' \
    's/^    assert same/    assert unknown/'
do
    mutate "$change"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
    [ "$rc" = 1 ] || fail "$change"
    grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Repeated arrays in proof assertions passed both modes, 2 traps and 8 refusals."
