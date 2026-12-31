# Proof scripts that a package keeps, under the Lean profile: one for the
# current goal, one for an earlier goal, one without a goal and a broken one.
# Then a recursive definition that Lean does not accept, whose message has to
# name the source. The part needs the installation of Lean, see lean.sh.
. "$tests/lib.sh"
[ -d "$elan" ] || { echo "scripts.sh: no Lean installation at $elan" >&2; exit 1; }
export ELAN_HOME=$elan KAMOTSU_JOBS=1
profile=saniwa/0.1
package kept kept -
file kept/src/main.mkt 'fn main() { assert true; assert 1 == 1; }'
cd kept
run prove
show Kamotsu.lock
id='main::main#s0.assert.1'
goal=$(sed -n '/^id = "main::main#s0.assert.1"/,/^goal/s/^goal = "\(.*\)"/\1/p' Kamotsu.lock)
[ -n "$goal" ] || note 'the lock names no goal'
old=sha256:0101010101010101010101010101010101010101010101010101010101010101
note 'The current goal'
file proofs/main/main.proof "-- @goal $id $goal
ukehi_auto"
run prove
run check
show Kamotsu.lock
run explain "$id"
note 'An earlier goal with a proof that still works'
file proofs/main/main.proof "-- @goal $id $old
ukehi_auto"
run explain "$id"
run check
run prove
json prove
note 'An earlier goal with a proof that fails'
file proofs/main/main.proof "-- @goal $id $old
exact absurd rfl"
run check
run prove
note 'The current goal with a proof that fails'
file proofs/main/main.proof "-- @goal $id $goal
exact absurd rfl"
run check
run prove
note 'A header without a digest, and one twice'
file proofs/main/main.proof '-- @goal broken'
run explain "$id"
run check
run prove
file proofs/main/main.proof "-- @goal $id $goal
ukehi_auto
-- @goal $id $goal
ukehi_auto"
run explain "$id"
json explain "$id"
run prove
note 'A goal that the program no longer has'
file proofs/main/main.proof "-- @goal $id $goal
ukehi_auto"
file src/main.mkt 'fn main() {}'
run check
run prove
cd ..
note 'A recursive definition without a bound'
package count count -
file count/src/main.mkt 'spec fn count(n: int) -> int
    decreases n
{ if n == 0 { 0 } else { 1 + count(n - 1) } }
fn main() { assert count(0) == 0; }'
cd count
run check
run prove
json prove
