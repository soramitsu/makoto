import ScalarHostBoundary
import CoreVCNativeJobs

/-! Turn a complete ordered list of verified host observations into
    ordinary scalar certificates. The regenerated syntax, translation
    fuel, hints and declaration identities stay unchanged. Only the
    erased arithmetic replay allowance may grow. -/

namespace Makoto.S1.ScalarHost
open NativeProof RuntimeRefinement RuntimeTrace RuntimeMachine HostMatrixSource
open EvidenceReplay DirectAffineGoal
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Bridge CoreVC CoreVC.Native

abbrev Suggest := Goal → Receipt → Option Verify.Plan

def prepared (x : Input) : Prepared :=
  MixedGoal.prepareSource x.ctx.ds x.claim x.ps x.depth .disabled x.hints x.fuel

def Item (suggest : Suggest) (calls : RuntimeRefinement.Calls) (base : Bytes)
    (g : Goal) (r : Receipt) : Prop :=
  ∃ p x, suggest g r = some p ∧ Verify.compile p g = some x ∧
    Compared calls original (r.expected base g) r.bytes (prepared x)

def raise (fuel : Nat) (p : Verify.Plan) : Verify.Plan :=
  { p with kernelFuel := max p.kernelFuel fuel }

variable {calls : RuntimeRefinement.Calls} {suggest : Suggest} {base : Bytes}
    {g : Goal} {r : Receipt} {p : Verify.Plan} {x : Input}
    {gs : List Goal} {rs : List Receipt}

theorem sameCompilation (seen : Verify.compile p g = some x) (fuel : Nat) :
    Verify.compile (raise fuel p) g =
      some {x with kernelFuel := max p.kernelFuel fuel} := by
  simp only [Verify.compile,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at seen ⊢
  obtain ⟨c,context,a,claim,hs,hyps,rfl⟩ := seen
  exact ⟨c,context,a,claim,hs,hyps,rfl⟩

theorem one (src : Source calls) (observed : Item suggest calls base g r) :
    ∃ p needed, suggest g r = some p ∧ ∀ fuel, needed ≤ fuel →
      Verify.one src.kernel base g r (raise fuel p) = true := by
  obtain ⟨p,x,proposal,seen,ok⟩ := observed
  obtain ⟨needed,ran⟩ := verified src (compared ok)
  refine ⟨p,needed,proposal,?_⟩
  intro fuel big
  apply Verify.one_iff.mpr
  exact ⟨_,sameCompilation seen fuel,ran _ (Nat.le_trans big (Nat.le_max_right _ _))⟩

def plans (suggest : Suggest) : List Goal → List Receipt → Option (List Verify.Plan)
  | [],[] => some []
  | g::gs,r::rs => return (← suggest g r) :: (← plans suggest gs rs)
  | _,_ => none

theorem series (src : Source calls) (observed : Each (Item suggest calls base) gs rs) :
    ∃ ps needed, plans suggest gs rs = some ps ∧ ∀ fuel, needed ≤ fuel →
      Verify.series src.kernel base gs rs (ps.map (raise fuel)) = true := by
  induction observed with
  | nil => exact ⟨[],0,rfl,fun _ _ => rfl⟩
  | cons head _ ih =>
    obtain ⟨p,first,proposal,ok⟩ := one src head
    obtain ⟨ps,rest,tail,ran⟩ := ih
    refine ⟨p::ps,max first rest,by simp [plans,proposal,tail],?_⟩
    intro fuel enough
    obtain ⟨a,b⟩ := Nat.max_le.mp enough
    simp [Verify.series,ok fuel a,ran fuel b]

theorem certified (src : Source calls) (observed : Each (Item suggest calls base) gs rs) :
    Each (Certified src.kernel base) gs rs := by
  obtain ⟨_,needed,_,yes⟩ := series src observed
  exact (Verify.complete_list (yes needed (Nat.le_refl _))).2

theorem matchingCount (bad : gs.length ≠ rs.length) :
    ¬Each (Item suggest calls base) gs rs := fun h => bad h.length

theorem noPlan (bad : suggest g r = none) : ¬ Item suggest calls base g r := by
  rintro ⟨_,_,seen,_⟩
  rw [bad] at seen
  contradiction

run_cmd do
  checkNativeProofAxioms ``sameCompilation
  checkNativeProofAxioms ``series
  checkNativeProofAxioms ``certified

end Makoto.S1.ScalarHost
