import HostMixedReceiptChains

/-! Resolve one explicit equality, or an in-range read of a repeated
    value. Only the value component is preserved. These replacements
    are never used on a proposition or under a binder. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Limits

def lookupValue (t : Term) : List Term → Term
  | [] => t
  | .bin .eq a b :: rest => if t = a then b else lookupValue t rest
  | _ :: rest => lookupValue t rest

def resolve (hs : List Term) : Term → Term
  | .get ty (.fill n v) (.int i) =>
    if 0 ≤ i ∧ i.toNat < n then v else .get ty (.fill n v) (.int i)
  | t => lookupValue t hs

def immediate (hs : List Term) : Term → Bool
  | .bin .eq a b => decide (resolve hs a = resolve hs b)
  | .bin .le a b => decide (Term.bin .le (resolve hs a) (resolve hs b) ∈ hs)
  | _ => false

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {hs : List Term}

theorem found (facts : ∀ h ∈ hs, h.holds p ρ) (t : Term) :
    (lookupValue t hs).val p ρ = t.val p ρ := by
  induction hs with
  | nil => rfl
  | cons a rest ih =>
    have tail := ih (fun h m => facts h (List.mem_cons_of_mem _ m))
    have known := facts a (by simp)
    cases a <;> try exact tail
    case bin op a b =>
      cases op <;> try exact tail
      rw [lookupValue]
      split
      · rename_i eq
        rw [eq]
        exact Eq.symm known
      exact tail

theorem resolved (facts : ∀ h ∈ hs, h.holds p ρ) (t : Term) :
    (resolve hs t).val p ρ = t.val p ρ := by
  unfold resolve
  split
  · split
    · rename_i inRange
      simp [nth,inRange.1,inRange.2]
    rfl
  exact found facts _

theorem immediateHolds (facts : ∀ h ∈ hs, h.holds p ρ) {t : Term}
    (ok : immediate hs t = true) : t.holds p ρ := by
  unfold immediate at ok
  split at ok
  · have yes := congrArg (fun x : Term => x.val p ρ) (of_decide_eq_true ok)
    simpa only [Term.holdsEq,resolved facts] using yes
  · have yes := facts _ (of_decide_eq_true ok)
    simpa only [Term.holdsLe,resolved facts] using yes
  contradiction

end Receipts.Limits

#print axioms Receipts.Limits.found
#print axioms Receipts.Limits.resolved
#print axioms Receipts.Limits.immediateHolds
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
