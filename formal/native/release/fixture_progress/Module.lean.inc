import ParseProgress
@formatter_import@import FixtureDomains
import @guard_model@
import Lean
namespace LiteralFixture@fid@
open Norito.Release.Guards Norito.Release.GuardReload
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
def start := @pc@
def code : Array Nat := #@code@
def guardBranch := @guard_branch@
def guardNext := @guard_next@
def guardFail := @guard_fail@
def cfg : Norito.Native.Flow.Env := ⟨@cfg@⟩
@walk@
@declarations@def child (sp : BitVec 64) : Nat × Nat → Prop
@children@  | _ => False
def visits : List (Nat × Nat) := [@visits@]
theorem follows : walk code @length@ start = some visits := by decide +kernel
theorem frozenCall : walk (code.set! @mutation@ 0x14000000) @length@ start = none := by decide +kernel
theorem nativeReturns @binders@ :
    walk code @length@ start = some visits ∧
    observes @observes@ ∧ claim (@@fixture@fid@) ∧ ∀ s ∈ visits, child (BitVec.ofNat 64 top) s := by
  refine ⟨follows,@guard_theorem@ top slide s t fits beforeFP afterFP stable trace,@@fixture@fid@,?_⟩
  have room : (@depth@ : BitVec 64) ≤ BitVec.ofNat 64 top := by
    change _ ≤ top % (2^64)
    rw [Nat.mod_eq_of_lt fits.2]
    exact fits.1
  intro point member
  simp only [visits,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with @cases@
@proofs@end LiteralFixture@fid@
open Lean in
run_cmd do
  let base := (← collectAxioms ``ParseProgress.nativeReturns)@formatter_axioms@
  for ax in ← collectAxioms ``LiteralFixture@fid@.nativeReturns do
    unless (base ++ #[`propext,`Classical.choice,`Quot.sound]).contains ax do throwError "unexpected axiom {ax}"
#print axioms LiteralFixture@fid@.nativeReturns
