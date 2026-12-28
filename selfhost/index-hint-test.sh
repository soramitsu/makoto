#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-index-hint.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Indexed lemma applications failed (%s)\n' "$1" >&2; exit 1; }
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
fn main() { let ok = check::sample([1u8, 2, 3]); assert ok; }
#file check
pub fn sample(a: [u8; 3]) -> bool {
    proof { prefix(a, 2); }
    true
}
#spec check
pub fn sample(a: [u8; 3]) -> bool ensures result;
#proof check
lemma at_index(e: Seq<u8>, i: int)
    requires 0 <= i && i < e.len()
    ensures e[i] == e[i]
{
    assert 0 <= i && i < e.len();
}
lemma prefix(e: Seq<u8>, n: int)
    requires 0 <= n && n <= e.len()
    ensures e.subrange(0, n).len() == n
{
    let d = e.subrange(0, n);
    assert forall |k in 0..n| e[k] == d[k] by {
        at_index(d, k);
        if k == 0 { at_index(e, k); }
        else if k == 1 { at_index(d, k); }
        else { assert k > 1; }
        assert k < n;
    };
    assert d.len() == n;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/at_index(d, k);/at_index(d, n);/'
trap_bad 's/at_index(e, k);/at_index(e, e.len());/'
trap_bad 's/assert k < n;/assert k != 0;/'
trap_bad 's/else if k == 1 { at_index(d, k); }/else if k == 1 { at_index(d, n); }/'
for change in 's/at_index(d, k);/at_index(d);/' \
    's/at_index(d, k);/at_index(d, true);/' \
    's/at_index(d, k);/at_index(d, x);/' \
    's/at_index(d, k);/unknown(d, k);/' \
    's/at_index(d, k);/sample(d);/' \
    's/at_index(d, k);/at_index(d, k)/' \
    's/at_index(e, k);/at_index(e, k, k);/' \
    's/at_index(e, k);/at_index(k, e);/' \
    's/assert d.len() == n;/assert d.len() == k;/' \
    's/else if k == 1/else if missing == 1/' \
    's/else if k == 1/else if 1/' \
    's/else { assert k > 1;/else { assert k > absent;/'
do
    mutate "$change"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
    [ "$rc" = 1 ] || fail "$change"
    grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Indexed lemma applications passed both modes, 4 traps and 12 refusals."
