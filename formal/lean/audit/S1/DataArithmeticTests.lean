import DataArithmeticMethod

/-! Use the computed Boolean value of a comparison only after
    proving its polarity under known value equalities. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Splicing
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def tested (hs : List Term) (es : Edges) (n : Nat) (x : Term) (b : Bool) : Term → Bool
  | .bin .eq y (.test _ a) =>
    x == y && boolean es n b (Receipts.Agreement.formula hs a)
  | _ => false

def enabled (hs : List Term) (es : Edges) (n : Nat) : Term → Bool
  | .bin .eq x (.node .Bool (.bool b) .nil) => hs.any (tested hs es n x b)
  | _ => false

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {es : Edges} {n : Nat}
    {hs : List Term} {t x : Term} {b : Bool}

theorem testedValue (facts : Receipts.Agreement.TrueAt p ρ hs) (edges : Ordered p ρ es)
    (yes : t.holds p ρ) (ok : tested hs es n x b t = true) :
    x.val p ρ = .bool b := by
  unfold tested at ok
  split at ok <;> try contradiction
  rename_i y q a
  obtain ⟨eq,found⟩ := Bool.and_eq_true_iff.mp ok
  have prop := (Receipts.Agreement.sameTruth facts a).symm.trans (polar edges found)
  rw [beq_iff_eq.mp eq,Term.holdsEq.mp yes,Term.valTest]
  cases b <;> simp [judged,prop]

theorem enabledTrue (facts : Receipts.Agreement.TrueAt p ρ hs) (edges : Ordered p ρ es)
    (ok : enabled hs es n t = true) : t.holds p ρ := by
  unfold enabled at ok
  split at ok <;> try contradiction
  obtain ⟨_,mem,pass⟩ := List.any_eq_true.mp ok
  exact testedValue facts edges (facts _ mem) pass

#print axioms testedValue
#print axioms enabledTrue
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Splicing
