import HostMixedReceiptWords

/-! The midpoint lies in the original interval. Both operands of the
    difference, the divisor, the base of the addition and the lower,
    order and upper premises are recovered from the actual terms. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Limits

def midpoint (hs : List Term) (lo hi : Int) : Term → Bool
  | .bin .add a d =>
    match resolve hs d with
    | .bin .div c (.int 2) =>
      match resolve hs c with
      | .bin .sub b x => decide (x = a ∧
        Term.bin .le (.int lo) a ∈ hs ∧
        Term.bin .le a b ∈ hs ∧
        Term.bin .le b (.int hi) ∈ hs)
      | _ => false
    | _ => false
  | _ => false

def range (hs : List Term) : Term → Term → Bool
  | .bin .le (.int lo) a, .bin .le b (.int hi) =>
    decide (a = b) && (word lo hi (resolve hs a) || midpoint hs lo hi a)
  | _, _ => false

def recognize (hs : List Term) : Term → Bool
  | .bin .and a b => (immediate hs a && immediate hs b) || range hs a b
  | t => immediate hs t

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {hs : List Term}

theorem between (facts : ∀ h ∈ hs, h.holds p ρ) {lo hi : Int} {t : Term}
    (ok : midpoint hs lo hi t = true) :
    lo ≤ (t.val p ρ).num ∧ (t.val p ρ).num ≤ hi := by
  unfold midpoint at ok
  split at ok <;> try contradiction
  rename_i a d
  split at ok <;> try contradiction
  rename_i c half
  split at ok <;> try contradiction
  rename_i b x diff
  obtain ⟨rfl,left,order,right⟩ := of_decide_eq_true ok
  have l := facts _ left
  have o := facts _ order
  have r := facts _ right
  have h := resolved facts d
  have k := resolved facts c
  rw [half] at h
  rw [diff] at k
  simp only [Term.holdsLe,Term.valInt,Image.numInt] at l o r
  simp only [Term.valBin,numeric,Term.valInt,Image.numInt,← h,← k]
  omega

theorem ranged (facts : ∀ h ∈ hs, h.holds p ρ) {a b : Term}
    (ok : range hs a b = true) : a.holds p ρ ∧ b.holds p ρ := by
  unfold range at ok
  split at ok
  · rename_i lo a b hi
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ok
    obtain ⟨rfl,test⟩ := ok
    simp only [Term.holdsLe,Term.valInt,Image.numInt]
    rcases test with useWord | mid
    · simpa only [resolved facts] using inWord (p := p) (ρ := ρ) useWord
    exact between facts mid
  contradiction

theorem recognized (facts : ∀ h ∈ hs, h.holds p ρ) {t : Term}
    (ok : recognize hs t = true) : t.holds p ρ := by
  unfold recognize at ok
  split at ok
  · simp only [Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with ⟨a,b⟩ | hit
    · exact ⟨immediateHolds facts a,immediateHolds facts b⟩
    exact ranged facts hit
  exact immediateHolds facts ok

def prove (g : Obligation) : Bool := recognize (Intervals.split g).hyps g.claim

theorem valid {g : Obligation} (pass : prove g = true) : g.Valid p := by
  apply Intervals.combined
  intro _ _ facts
  exact recognized facts pass

end Receipts.Limits

#print axioms Receipts.Limits.between
#print axioms Receipts.Limits.ranged
#print axioms Receipts.Limits.recognized
#print axioms Receipts.Limits.valid
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
