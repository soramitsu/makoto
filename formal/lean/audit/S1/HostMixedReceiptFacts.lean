import HostMixedReceiptWindow

/-! A concrete right-hand side of a positive equality determines the
    left-hand value, including a field of an otherwise unknown record.
    Only value comparisons can use these equalities. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Consequences

def fromEquality (s : Store) (t : Term) : Term → Option Image
  | .bin .eq a b => if t = a then read s b else none
  | _ => none

def observation (s : Store) (t : Term) : List Term → Option Image
  | [] => read s t
  | a :: rest => match fromEquality s t a with
    | some x => some x
    | none => observation s t rest

def compareValues (s : Store) (hs : List Term) : Term → Bool
  | .bin op a b => (observation s a hs).any fun x =>
    (observation s b hs).any fun y => testValue x y true op
  | _ => false

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {s : Store}

theorem equalityValue (known : Known s ρ) {t a : Term} {x : Image}
    (holds : a.holds p ρ) (ok : fromEquality s t a = some x) : t.val p ρ = x := by
  unfold fromEquality at ok
  split at ok
  · split at ok
    · rename_i eq
      rw [Term.holdsEq] at holds
      rw [eq,holds]
      exact evaluated known ok
    contradiction
  contradiction

theorem observed (known : Known s ρ) {t : Term} {hs : List Term} {x : Image}
    (hyps : ∀ h ∈ hs, h.holds p ρ) (ok : observation s t hs = some x) :
    t.val p ρ = x := by
  induction hs with
  | nil => exact evaluated known ok
  | cons a rest ih =>
    rw [observation] at ok
    split at ok
    · cases ok
      exact equalityValue known (hyps a (by simp)) (by assumption)
    exact ih (fun h m => hyps h (List.mem_cons_of_mem _ m)) ok

theorem comparedValues (known : Known s ρ) {t : Term} {hs : List Term}
    (hyps : ∀ h ∈ hs, h.holds p ρ) (ok : compareValues s hs t = true) : t.holds p ρ := by
  unfold compareValues at ok
  split at ok
  · rename_i op a b
    simp only [Option.any_eq_true] at ok
    obtain ⟨x,h,y,k,yes⟩ := ok
    have av := observed known hyps h
    have bv := observed known hyps k
    cases op <;> simp [testValue,av,bv] at yes ⊢ <;>
      first | exact matched yes | exact different yes | exact yes
  contradiction

end Receipts.Consequences

#print axioms Receipts.Consequences.equalityValue
#print axioms Receipts.Consequences.observed
#print axioms Receipts.Consequences.comparedValues
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
