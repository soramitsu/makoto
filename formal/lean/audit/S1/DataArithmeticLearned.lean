import DataArithmeticTests

/-! Retain conclusions only for guards proved from the input facts.
    Rewrite values without crossing a binder. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Splicing
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def select (hs : List Term) (es : Edges) (n : Nat) : Term → List Term
  | .bin .imp guard answer =>
    if boolean es n true guard || enabled hs es n guard then Receipts.Intervals.pieces answer else []
  | _ => []

def expand (n : Nat) (g : Obligation) : Obligation :=
  let es := Ranges.network (additional g)
  {g with hyps := g.hyps ++ g.hyps.flatMap (select g.hyps es n)}

def normal (hs : List Term) (a : Term) :=
  Receipts.Limits.resolve hs (Receipts.Agreement.normal hs (Receipts.Agreement.normal hs a))

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {es : Edges} {n : Nat}
    {g : Obligation} {hs : List Term} {t : Term}

theorem selected (facts : Receipts.Agreement.TrueAt p ρ hs) (edges : Ordered p ρ es) (yes : t.holds p ρ) :
    Receipts.Agreement.TrueAt p ρ (select hs es n t) := by
  unfold select
  split
  · split
    · rename_i ok
      apply Receipts.Intervals.implied
      apply yes
      rcases Bool.or_eq_true_iff.mp ok with ordinary | viaTest
      · exact (polar edges ordinary).mpr rfl
      exact enabledTrue facts edges viaTest
    exact fun _ h => by cases h
  exact fun _ h => by cases h

theorem expanded (facts : Receipts.Agreement.TrueAt p ρ g.hyps) :
    Receipts.Agreement.TrueAt p ρ (expand n g).hyps := by
  intro h mem
  rcases List.mem_append.mp mem with old | fresh
  · exact facts _ old
  obtain ⟨a,known,found⟩ := List.mem_flatMap.mp fresh
  exact selected facts (Ranges.justified (introduced (g := g) facts)) (facts a known) h found

theorem same (facts : Receipts.Agreement.TrueAt p ρ hs) (t : Term) :
    (normal hs t).val p ρ = t.val p ρ := by
  unfold normal
  rw [Receipts.Limits.resolved facts,Receipts.Agreement.sameValue facts,
    Receipts.Agreement.sameValue facts]

#print axioms selected
#print axioms expanded
#print axioms same
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Splicing
