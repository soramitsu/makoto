import Utf8Complete
import EmptyProgress
import BulkEntries
import TextFixtureDomains
import @guard_model@
import Lean
namespace TextFixtureProgress
open Norito.Native.Flow Norito.Release.Bounds
open Norito.Release.Utf8Progress Norito.Release.Guards Norito.Release.GuardReload
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
def base := @pc@
def code : Array Nat := #@code@
def cfg : Env := ⟨@cfg@⟩
def guardBranch := @guard_branch@
def guardNext := @guard_next@
def guardFail := @guard_fail@
@walk@
def Child (p dest cap : Nat) : Prop :=
@predicates@  False
set_option linter.unusedSimpArgs false in
section
@children@end
@nodes@theorem nativeReturns @binders@ :
    Returns Child (observes @observes@) @pc@ @bound@ ∧
    discharged (@@textFixture) ∧ discharged (@@fixtureInitialized) ∧ discharged (@@memcpyCopiesZero) :=
  ⟨node@pc@ (@guard_theorem@ top result slide s t fits beforeFP afterFP stable trace), @@textFixture,@@fixtureInitialized,@@memcpyCopiesZero⟩
end TextFixtureProgress
open Lean in
run_cmd do
  for n in [``TextFixtureProgress.nativeReturns, ``TextFixtureProgress.stuckFill] do
    for ax in ← collectAxioms n do
      unless [``propext,``Quot.sound,``Classical.choice].contains ax do throwError "unexpected axiom {ax}"
#print axioms TextFixtureProgress.nativeReturns
