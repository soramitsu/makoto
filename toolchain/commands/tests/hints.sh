# The hint of an assertion chooses the tactic of the search with Lean. `explain`
# names it, and needs no Lean. tactics.sh compares the proofs that they find.
. "$tests/lib.sh"
export KAMOTSU_JOBS=1
profile=saniwa/0.1
package hint hint hint
file hint/src/hint.spec.mkt 'pub spec fn twice(n: int) -> int { n+n }
pub spec fn thrice(n: int) -> int { twice(n)+n }'
file hint/src/hint.mkt '// Only claims.'
file hint/src/hint.proof.mkt 'pub lemma each(x: u32, m: u32, n: int)
    ensures n == n
{
    assert (x ^ m) ^ m == x by bits;
    assert n+1 > n by arith;
    assert 2+2 == 4 by compute;
    assert twice(n) == 2*n by unfold(twice);
    assert thrice(n) == 3*n by unfold(thrice, twice);
    assert n+2 > n by auto;
    assert n+3 > n;
}'
cd hint
for site in 0 1 2 3 4 5 6; do run explain "hint::each#s$site.assert.1"; done
run explain 'hint::each#d.lemma.1'
json explain 'hint::each#s0.assert.1'
cd ..
note 'The same hints in the body of a function'
package body body -
file body/src/main.mkt 'fn same(x: u32, m: u32) -> u32
    ensures result == x
{
    let y = (x ^ m) ^ m;
    assert (x ^ m) ^ m == x by bits;
    assert x <= 4294967295 by arith;
    assert 2+2 == 4 by compute;
    assert y == y by auto;
    y
}

fn main() { same(1, 2); }'
cd body
for site in 2 3 4 5; do run explain "main::same#s$site.assert.1"; done
cd ..
