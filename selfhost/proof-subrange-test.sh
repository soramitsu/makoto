#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-proof-subrange.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Local byte sequences in proofs failed (%s)\n' "$1" >&2; exit 1; }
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
lemma prefix(e: Seq<u8>, n: int)
    requires 0 <= n && n <= e.len()
    ensures e.subrange(0, n).len() == n
{
    let d = e.subrange(0, n);
    assert forall |k in 0..n| e[k] == d[k];
    assert d.len() == n;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/d.len() == n;/d.len() != n;/'
trap_bad 's/e\[k\] == d\[k\]/e[k] != d[k]/'
for change in 's/let d = e/let d = absent/' \
    's/let d = e/let d = n/' \
    's/let d = e/let n = e/' \
    's/let d = e/let e = e/' \
    's/let d = e/let d: u8 = e/' \
    's/let d = e.subrange(0, n)/let d = e.subrange(0)/' \
    's/let d = e.subrange(0, n)/let d = e.subrange(true, n)/' \
    's/d\[k\]/d[false]/' \
    's/d.len()/d.nope()/'
do
    mutate "$change"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
    [ "$rc" = 1 ] || fail "$change"
    grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Local byte sequences in proofs passed both modes, 2 traps and 9 refusals."
