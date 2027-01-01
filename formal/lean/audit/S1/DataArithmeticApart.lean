import DataArithmeticDivision

/-! Preserve a read across a different indexed write. Translate
    disequality to numeric indices only for two established integer values. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.ReadAlias
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def unequal (vs : List Var) (hs : List Term) (x y : Term) :=
  Splicing.scalar vs x && Splicing.scalar vs y &&
    (decide (Term.bin .ne x y ∈ hs) || decide (Term.bin .ne y x ∈ hs))

def skip (vs : List Var) (hs : List Term) : Term → Term
  | .get ty (.set q a i v) j =>
    if unequal vs hs (Receipts.Agreement.normal hs i) (Receipts.Agreement.normal hs j)
    then .get ty a j else .get ty (.set q a i v) j
  | t => t

theorem otherIndex (xs : List Image) (d v : Image) (i j : Int) (ne : i ≠ j) :
    nth d (Goal.replace xs i v) j = nth d xs j := by
  by_cases inside : 0 ≤ i
  · by_cases visible : 0 ≤ j
    · have other : i.toNat ≠ j.toNat := by omega
      simp only [nth,Goal.replace,if_pos inside,if_pos visible,List.getElem?_set_ne other]
    simp [nth,visible]
  simp [Goal.replace,inside]

variable [Meaning] {p : Schema.Program} {ρ : Valuation}
    {vs : List Var} {hs : List Term} {x y : Term}

theorem different (typed : Receipts.Fields.Appropriate p ρ vs)
    (known : Receipts.Agreement.TrueAt p ρ hs) (ok : unequal vs hs x y = true) :
    (x.val p ρ).num ≠ (y.val p ρ).num := by
  simp only [unequal,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨left,right⟩,disjoint⟩ := ok
  intro same
  have eq : x.val p ρ = y.val p ρ := by
    rw [Splicing.scalarImage typed left,Splicing.scalarImage typed right,same]
  rcases disjoint with forward | reverse
  · exact known _ forward eq
  exact known _ reverse eq.symm

theorem unaffected (typed : Receipts.Fields.Appropriate p ρ vs)
    (known : Receipts.Agreement.TrueAt p ρ hs) (t : Term) :
    (skip vs hs t).val p ρ = t.val p ρ := by
  unfold skip
  split <;> try rfl
  split <;> try rfl
  rename_i ok
  have ne := different typed known ok
  simp only [Receipts.Agreement.sameValue known] at ne
  simp only [Term.valGet,Term.valSet,Image.childrenNode]
  exact (otherIndex _ _ _ _ _ ne).symm

#print axioms otherIndex
#print axioms different
#print axioms unaffected
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.ReadAlias
