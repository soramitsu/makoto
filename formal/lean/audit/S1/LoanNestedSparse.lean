import LoanNestedReplay
import CoreVCNativeKernel

/-! Refute a sparse counterexample using the original successful host calls.
A proposed matrix with fewer rows must give exactly the same ordered calls,
including every cell limb, weight and column count. -/
namespace Makoto.S1.Bridge.LoanGoals.LoanWeights.Sparse
open Makoto.S1.CoreVC.Native NativeProof EvidenceReplay HostMatrixSource
set_option autoImplicit false
set_option maxHeartbeats 12000000

def good (k : DirectAffineGoal.Kernel) (fuel : Nat) : Dispatch → Bool
  | .invoke data chosen cols =>
    decide (CoreExec.observe k.program fuel k.entryId [.words data,.words chosen,.word cols] none =
      some (.flag true,none))
  | _ => false

theorem same (k : DirectAffineGoal.Kernel) (fuel : Nat) (m : Matrix) (w : Weights) :
    good k fuel (build m w) = MixedReceipt.invoke k fuel m w := by
  unfold MixedReceipt.invoke
  cases build m w <;> rfl

theorem passed (k : DirectAffineGoal.Kernel) {fuel p weights}
    (checked : ShortWire.verify fuel p weights = some ()) :
    ∃ calls, issued p weights = some calls ∧ calls ≠ [] ∧ calls.all (good k fuel) = true := by
  unfold ShortWire.verify at checked
  unfold issued
  cases packed : pack p with
  | none => simp [packed] at checked
  | some ms =>
    simp [packed,guard,Option.bind_eq_some_iff] at checked
    obtain ⟨⟨nonempty,eq⟩,ok⟩ := checked
    refine ⟨(ms.zip weights).map (fun (m,u) => build m u),by simp [eq,guard],?_,?_⟩
    · intro empty
      have lengths := congrArg List.length empty
      simp [eq] at lengths
      exact nonempty (List.length_eq_zero_iff.mp (eq.trans (by simp [lengths])))
    · apply List.all_eq_true.mpr
      intro call mem
      obtain ⟨⟨m,u⟩,included,rfl⟩ := List.mem_map.mp mem
      rw [same]
      exact ShortReplay.successful k fuel m u (ok m u included)

theorem refutes (k : DirectAffineGoal.Kernel) {fuel p weights width}
    {rows : Branches} {small : List Weights}
    (checked : ShortWire.verify fuel p weights = some ())
    (identical : issued (some (width,rows)) small = issued p weights)
    (range : small.all (fun v => v.all (fun w => w.toNat < 2^63)) = true)
    (xs : List Int) (size : xs.length = width) : TranslateRoots.Refutes xs rows := by
  subst width
  obtain ⟨calls,h,ne,ok⟩ := passed k checked
  rw [h] at identical
  apply DirectAffineGoal.accepted_refutes k
  apply MixedReceipt.accepted k fuel _ _ small
  cases packed : MixedReceipt.pack xs.length rows with
  | none => simp [issued,pack,packed] at identical
  | some ms =>
    simp [issued,pack,packed,guard,Option.bind_eq_some_iff] at identical
    obtain ⟨eq,rfl⟩ := identical
    have live : ms ≠ [] := by intro empty; simp [empty] at ne
    unfold MixedReceipt.check
    rw [packed]
    change (!ms.isEmpty && ms.length == small.length &&
      small.all (fun v => v.all (fun w => w.toNat < 2^63)) &&
      (ms.zip small).all (fun (n,v) => MixedReceipt.invoke k fuel n v)) = true
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨by simp [live],by simp [eq]⟩,range⟩,?_⟩
    apply List.all_eq_true.mpr
    rintro ⟨m,w⟩ mem
    rw [← same]
    exact List.all_eq_true.mp ok _ (List.mem_map.mpr ⟨(m,w),mem,rfl⟩)

theorem cons {xs cells rs} (proof : 0 ≤ value (Prefix.rowOf cells) xs)
    (tail : Passes xs (List.map Prefix.rowOf rs)) :
    Passes xs (List.map Prefix.rowOf (cells::rs)) := by
  intro r mem
  rcases List.mem_cons.mp mem with rfl|h
  · exact proof
  · exact tail r h

theorem empty {xs} : Passes xs (List.map Prefix.rowOf []) := by simp [Passes]

#print axioms passed
#print axioms refutes
end Makoto.S1.Bridge.LoanGoals.LoanWeights.Sparse
