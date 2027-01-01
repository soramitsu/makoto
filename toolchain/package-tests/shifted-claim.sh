# A premise about `t + 1` does not prove the claim about `t`. The lemmas
# direct, folded, one_predicate and called are false for n = 2, t = 0, u = -1.
. "$here/lib.sh"
language=0.2.0 profile=makoto-linear/4
package shifted shifted shifted
cat > shifted/src/shifted.mkt <<'END'
fn id(x: usize) -> usize ensures result == x { x }
END
cat > shifted/src/shifted.spec.mkt <<'END'
pub spec fn avoids(n: int, t: int) -> bool { forall |i in 0..n| i != t }
pub spec fn small(t: int, u: int) -> bool { t <= u }
pub spec fn guarded(n: int, t: int, u: int) -> bool { small(t, u) == avoids(n, t + 1) }
END
cat > shifted/src/shifted.proof.mkt <<'END'
pub lemma direct(n: int, t: int, u: int)
    requires (t <= u) == avoids(n, t + 1)
    requires u < t
    ensures avoids(n, t)
{}
pub lemma folded(n: int, t: int, u: int)
    requires small(t, u) == avoids(n, t + 1)
    requires u < t
    ensures avoids(n, t)
{}
pub lemma one_predicate(n: int, t: int, u: int)
    requires guarded(n, t, u) && u < t
    ensures avoids(n, t)
{}
lemma same(n: int, t: int, u: int)
    requires guarded(n, t, u)
    ensures small(t, u) == avoids(n, t + 1)
{}
pub lemma called(n: int, t: int, u: int)
    requires guarded(n, t, u) && u < t
    ensures avoids(n, t)
{
    same(n, t, u);
}
pub lemma honest(n: int, t: int, u: int)
    requires small(t, u) == avoids(n, t)
    requires t <= u
    ensures avoids(n, t)
{}
END
run --package shifted proof-coverage --report "$work/report.json"
must test -s report.json
flat report.json | awk '
    match($1, /^\.obligations\[[0-9]+\]\./) { at = substr($1, 14, RLENGTH - 15); name = substr($1, RLENGTH + 1)
        if (name == "id") id[at] = $2; if (name == "replayed") print id[at] ": " ($2 == "true" ? "proved" : "open") }' | LC_ALL=C sort | record 'the goals of the report'
json --package shifted prove
brief every
