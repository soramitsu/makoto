import DataArithmeticDecision

/-! The midpoint of a strictly increasing integer interval lies in
    its half-open range. Resolve the displacement and divisor using actual assignments. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Division
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def midpoint (hs : List Term) (es : Edges) (n : Nat) : Term → List Term
  | .bin .eq x (.bin .add a b) =>
    match Receipts.Limits.resolve hs b with
    | .bin .div c (.int 2) =>
      match Receipts.Limits.resolve hs c with
      | .bin .sub y z =>
        if z == a && path es n a y (-1) then [.bin .le a x,.bin .lt x y] else []
      | _ => []
    | _ => []
  | _ => []

def sumBound (es : Edges) (n : Nat) (pair : Term × Term) : List Term :=
  if path es n (.int 0) pair.1 0 && path es n (.int 0) pair.2 0 then
    [.bin .le (.int 0) (.bin .add pair.1 pair.2)]
  else []

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {hs : List Term}
    {es : Edges} {t : Term} {n : Nat}

theorem bisected (facts : Receipts.Agreement.TrueAt p ρ hs) (known : Ordered p ρ es)
    (yes : t.holds p ρ) : Receipts.Agreement.TrueAt p ρ (midpoint hs es n t) := by
  intro h mem
  unfold midpoint at mem
  split at mem <;> try contradiction
  rename_i x a b
  split at mem <;> try contradiction
  rename_i c half
  split at mem <;> try contradiction
  rename_i y z diff
  split at mem <;> try contradiction
  rename_i ok
  obtain ⟨eq,less⟩ := Bool.and_eq_true_iff.mp ok
  have progress := along known less
  have d := Receipts.Limits.resolved facts b
  have f := Receipts.Limits.resolved facts c
  rw [half] at d
  rw [diff,beq_iff_eq.mp eq] at f
  have result : (x.val p ρ).num = (a.val p ρ).num +
      ((y.val p ρ).num - (a.val p ρ).num) / 2 := by
    simp only [Term.holdsEq.mp yes,Term.valBin,numeric,Term.valInt,Image.numInt,← d,← f]
  rcases List.mem_cons.mp mem with rfl | last
  · rw [Term.holdsLe]
    omega
  obtain rfl := List.mem_singleton.mp last
  rw [Term.holdsLt]
  omega

theorem summed (known : Ordered p ρ es) (pair : Term × Term) :
    Receipts.Agreement.TrueAt p ρ (sumBound es n pair) := by
  intro h mem
  unfold sumBound at mem
  split at mem <;> try contradiction
  rename_i ok
  obtain rfl := List.mem_singleton.mp mem
  have a := along known (Bool.and_eq_true_iff.mp ok).1
  have b := along known (Bool.and_eq_true_iff.mp ok).2
  simp only [Term.holdsLe,Term.valInt,Term.valBin,numeric,Image.numInt] at a b ⊢
  omega

#print axioms bisected
#print axioms summed
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Division
