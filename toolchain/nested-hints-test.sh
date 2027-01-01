#!/bin/sh
# Each by block checks its instantiations in the enclosing quantified scope.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-nested-hints.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod order;
fn main() {
    let done = order::probe([2u8, 4, 8, 16]);
    assert done;
}
#file order
pub fn probe(a: [u8; 4]) -> bool {
    proof { verify(a, 4); }
    true
}
#spec order
pub fn probe(a: [u8; 4]) -> bool ensures result;
#proof order
lemma pair(v: Seq<u8>, a: int, b: int)
    requires 0 <= a && a < b && b < v.len()
    ensures v[a] == v[a] && v[b] == v[b]
{
    assert a < b;
}
lemma verify(v: Seq<u8>, n: int)
    requires 0 <= n && n <= v.len()
    ensures n <= v.len()
{
    assert forall |j in 0..n| j < n by {
        assert forall |i in 0..j| i < j by {
            pair(v, i, j);
            if i > 0 {
                assert forall |k in 0..i| k < j && k < i by {
                    pair(v, k, j);
                    pair(v, k, i);
                    assert v[k] == v[k];
                };
            } else { assert i == 0; }
        };
        assert j < n;
    };
    assert forall |t in 0..n| t < n by {
        assert t < n;
    };
    assert n <= v.len();
}
MKT
build() {
    "$tool" < "$1" > "$work/code.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/code.c" -o "$work/app"
}
edit() {
    sed "$1" "$work/input" > "$work/bad"
    if cmp -s "$work/input" "$work/bad"; then echo "Edit missing $1" >&2; exit 1; fi
}
for tool do
    build "$work/input"
    "$work/app"
    for change in 's/pair(v, i, j);/pair(v, i, missing);/' \
        's/pair(v, i, j);/pair(v, i, true);/' \
        's/pair(v, k, i);/pair(v, k);/' \
        's/pair(v, k, i);/pair(v, k, i)/' \
        's/0\.\.j| i/0..missing| i/' \
        's/0\.\.j| i/0..true| i/' \
        's/|i in 0\.\.j|/|j in 0..j|/' \
        's/|i in 0\.\.j|/|i in 0..i|/' \
        's/i < j by/i by/' \
        's/i < j by/i < j with/' \
        's/i < j by {/i < j by arith {/' \
        's/else { assert i == 0;/else { assert k == 0;/' \
        's/assert j < n;/assert i < n;/' \
        's/assert t < n;/assert t < j;/' \
        's/assert n <= v.len();/assert i <= v.len();/' \
        's/assert n <= v.len();/assert j <= v.len();/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/pair(v, i, j);/pair(v, j, i);/' \
        's/pair(v, k, i);/pair(v, k, k);/' \
        's/k < j \&\& k < i by/k > j by/' \
        's/i < j by/i > j by/' \
        's/assert v\[k\] == v\[k\];/assert v[k] != v[k];/' \
        's/else { assert i == 0;/else { assert i != 0;/' \
        's/assert j < n;/assert j > n;/'; do
        edit "$change"
        build "$work/bad"
        rc=0
        "$work/app" > "$work/log" 2>&1 || rc=$?
        if [ "$rc" != 101 ] || ! grep -q 'Makoto runtime check failed' "$work/log"; then
            echo "Expected trap for $change ($rc)" >&2
            exit 1
        fi
    done
done
echo 'nested-hints-test passed with 16 refusals and 7 traps.'
