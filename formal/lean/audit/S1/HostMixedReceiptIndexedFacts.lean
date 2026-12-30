import HostMixedReceiptReadType

/-! For distinct observed indices, argument equality implies read
    equality. A nonzero read requires both actual range inequalities.
    Compare native_proof/reads.rs. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Indexed

def reads : Term → List Term
  | .get ty a i => [.get ty a i]
  | .bin _ a b => reads a ++ reads b
  | .not t | .neg t | .test _ t => reads t
  | _ => []

def simplified (hs : List Term) (q : Term) : Term :=
  if q ∈ hs then .prop true else q

def combined (lo hi : Term) : Term :=
  if lo = .prop true then hi else if hi = .prop true then lo else .bin .and lo hi

def rangeFact (hs : List Term) : Term → List Term
  | .get ty a i =>
    let lo := simplified hs (.bin .le (.int 0) i)
    let hi := simplified hs (.bin .lt i (.len a))
    let cond := combined lo hi
    if cond = .prop true then [] else [.bin .or cond (.bin .eq (.get ty a i) (.int 0))]
  | _ => []

def sameRead (x y : Term) : List Term :=
  match x,y with
  | .get k a i, .get l b j =>
    if k = l ∧ a = b ∧ i ≠ j then [.bin .imp (.bin .eq i j) (.bin .eq x y)]
    else []
  | _,_ => []

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {t x y : Term}

theorem congruent : Agreement.TrueAt p ρ (sameRead x y) := by
  intro q mem
  unfold sameRead at mem
  split at mem <;> try contradiction
  split at mem <;> try contradiction
  rename_i h
  obtain ⟨rfl,rfl,_⟩ := h
  cases List.mem_singleton.mp mem
  simp only [Term.holdsImp,Term.holdsEq,Term.valGet]
  intro same
  rw [same]

theorem inRange {ty : Schema.Ty} {a i : Term} (yes : Fields.scalar ty = true)
    (nonzero : (Term.get ty a i).val p ρ ≠ .int 0) :
    (Term.bin .le (.int 0) i).holds p ρ ∧ (Term.bin .lt i (.len a)).holds p ρ := by
  simp only [Term.valGet,defaultZero yes,nth] at nonzero
  split at nonzero <;> try contradiction
  rename_i lo
  refine ⟨lo,?_⟩
  simp only [Term.holdsLt,Term.valLen,Image.numInt]
  apply Classical.byContradiction
  intro hi
  have bad : (a.val p ρ).children.length ≤ (i.val p ρ).num.toNat := by omega
  rw [List.getElem?_eq_none bad] at nonzero
  exact nonzero rfl

theorem retained {hs : List Term} (yes : t.holds p ρ) : (simplified hs t).holds p ρ := by
  unfold simplified
  split
  · simp
  exact yes

theorem ranges {vs : List Var} {hs : List Term} (seen : readable vs t = true) :
    Agreement.TrueAt p ρ (rangeFact hs t) := by
  intro q mem
  unfold readable at seen
  split at seen <;> try contradiction
  rename_i ty n i
  have scalar := ((Bool.and_eq_true _ _).mp seen).1
  rw [rangeFact] at mem
  split at mem <;> try contradiction
  cases List.mem_singleton.mp mem
  rw [Term.holdsOr,Term.holdsEq,Term.valInt]
  by_cases zero : (Term.get ty (.var n) i).val p ρ = .int 0
  · exact .inr zero
  left
  obtain ⟨lo,hi⟩ := inRange scalar zero
  unfold combined
  split
  · exact retained hi
  split
  · exact retained lo
  exact ⟨retained lo,retained hi⟩

end Receipts.Indexed

#print axioms Receipts.Indexed.congruent
#print axioms Receipts.Indexed.inRange
#print axioms Receipts.Indexed.retained
#print axioms Receipts.Indexed.ranges
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
