# The native checker proves one of two goals, and Lean the other one with a
# script that the package keeps. The commands then need the goals, and what
# both found, as after a native run. The part needs the installation of Lean,
# see lean.sh.
. "$tests/lib.sh"
[ -d "$elan" ] || { echo "mixed.sh: no Lean installation at $elan" >&2; exit 1; }
export ELAN_HOME=$elan KAMOTSU_JOBS=1
profile=saniwa/0.1
package mixed mixed -
file mixed/src/main.mkt 'lemma above(n: int)
    ensures exists |i: int| i > n
{
}

lemma larger(a: int)
    ensures a + 1 > a
{
}

fn main() {}'
file mixed/proofs/main/above.proof '-- @goal main::above#d.lemma.1 sha256:509778ee06c47cbba5eed7499032ab488498575c30b94a26a3d64d0572ab64b3
intro n
exact ⟨n + 1, by omega⟩'
# A build, another one after a change, and what the history says about both.
builds() {
    run build
    printf '// A comment.\n' >> src/main.mkt
    run build
    for name in check goals search replay native; do run why --rebuild "$name"; done
}
cd mixed
run check
json check
run check --strict-dependencies
builds
run proof-coverage
json proof-coverage
run prove
show Kamotsu.lock
cd ..
note 'The native checker does not run, because it has no schema for the definition'
package range range -
file range/src/main.mkt 'spec fn any(n: int) -> bool
    decreases n
{
    n > 0 && exists |i in 0..n| any(i)
}

fn main() {}'
cd range
builds
