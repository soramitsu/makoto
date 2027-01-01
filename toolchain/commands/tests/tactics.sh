# The proofs that the search with the pinned Lean finds for each hint of an
# assertion. The report has the digest of each proof, which shows another tactic
# even where it proves the same goal.
# The part needs the installation of Lean, whose place is in $elan. See hints.sh.
. "$tests/lib.sh"
[ -d "$elan" ] || { echo "tactics.sh: no Lean installation at $elan" >&2; exit 1; }
export ELAN_HOME=$elan KAMOTSU_JOBS=1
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
run prove --report ../report.json
show ../report.json
