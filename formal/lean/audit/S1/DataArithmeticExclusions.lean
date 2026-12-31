import DataArithmeticGuarded

/-! A numeric bound becomes strict when both values are integers
    and the original hypotheses exclude their equality. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Splicing
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def rejectEqual (vs : List Var) (es : Edges) (n : Nat) (a b : Term) : List Term :=
  if scalar vs a && scalar vs b then
    if path es n a b 0 then [.bin .lt a b]
    else if path es n b a 0 then [.bin .lt b a]
    else []
  else []

def narrow (vs : List Var) (es : Edges) (n : Nat) : Term → List Term
  | .bin .ne a b | .not (.bin .eq a b) => rejectEqual vs es n a b
  | _ => []

def refineBounds (n : Nat) (g : Obligation) : Obligation :=
  let es := Ranges.network (additional g)
  {g with hyps := g.hyps ++ g.hyps.flatMap (narrow g.binders es n)}

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {g : Obligation}
    {es : Edges} {vs : List Var} {n : Nat} {a b t : Term}

theorem rejected (typed : Receipts.Fields.Appropriate p ρ vs) (known : Ordered p ρ es)
    (ne : a.val p ρ ≠ b.val p ρ) : Receipts.Agreement.TrueAt p ρ (rejectEqual vs es n a b) := by
  intro h mem
  unfold rejectEqual at mem
  split at mem <;> try contradiction
  rename_i ok
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  have different : (a.val p ρ).num ≠ (b.val p ρ).num := by
    intro eq
    exact ne (by rw [scalarImage typed left,scalarImage typed right,eq])
  split at mem
  · rename_i pass
    obtain rfl := List.mem_singleton.mp mem
    have le := along known pass
    rw [Term.holdsLt]
    omega
  split at mem <;> try contradiction
  rename_i pass
  obtain rfl := List.mem_singleton.mp mem
  have le := along known pass
  rw [Term.holdsLt]
  omega

theorem narrowed (typed : Receipts.Fields.Appropriate p ρ vs) (known : Ordered p ρ es)
    (yes : t.holds p ρ) : Receipts.Agreement.TrueAt p ρ (narrow vs es n t) := by
  unfold narrow
  split
  · exact rejected typed known yes
  · exact rejected typed known yes
  exact fun _ m => by cases m

theorem refined (typed : Receipts.Fields.Appropriate p ρ g.binders)
    (facts : Receipts.Agreement.TrueAt p ρ g.hyps) :
    Receipts.Agreement.TrueAt p ρ (refineBounds n g).hyps := by
  intro h mem
  rcases List.mem_append.mp mem with old | new
  · exact facts _ old
  obtain ⟨t,prior,hit⟩ := List.mem_flatMap.mp new
  exact narrowed typed (Ranges.justified (introduced (g := g) facts)) (facts t prior) h hit

#print axioms rejected
#print axioms narrowed
#print axioms refined
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Splicing
