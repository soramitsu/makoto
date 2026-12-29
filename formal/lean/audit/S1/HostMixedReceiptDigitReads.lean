import HostMixedReceiptDigitValues

/-! The endpoint tests and default equations are consequences of
    indexed access. Equal indices name the same byte. Aliases rewrite
    only value expressions and reflected tests outside binders. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Digits.Triple
open Reads

def guards (s : Triple) (n : Nat) : List Term :=
  [defaultAt (((Term.int 0).le s.index).and (guardAt s.list s.index)) n,
   copyAt (s.left.eq s.index) (n+1) n,
   defaultAt (guardAt s.list s.left) (n+1),
   copyAt (s.right.eq s.index) (n+2) n]

def change (s : Triple) (n : Nat) (t : Term) : Term :=
  Contextual.tested (s.aliases n) (Agreement.formula (s.aliases n) t)

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {s : Triple} {n : Nat}

theorem defaultValue (s : Triple) (i : Term) :
    (((Term.int 0).le i).and (guardAt s.list i)).holds p ρ ∨
    (s.read i).val p ρ = .int 0 := by
  simp only [guardAt,Term.holdsAnd,Term.holdsLe,Term.holdsLt,Term.valInt,Term.valLen,
    Image.numInt,read,Term.valGet,nth]
  split
  · by_cases lt : (i.val p ρ).num < (s.list.val p ρ).children.length
    · exact .inl ⟨by assumption,lt⟩
    right
    rw [List.getElem?_eq_none (by omega)]
    rfl
  exact .inr rfl

theorem entailed (facts : ∀ h ∈ s.aliases n, h.holds p ρ) :
    ∀ t ∈ s.guards n, t.holds p ρ := by
  simp only [aliases,List.forall_mem_cons,Term.holdsEq] at facts
  obtain ⟨first,second,third,_⟩ := facts
  simp only [guards,List.forall_mem_cons,defaultAt,copyAt,Term.holdsOr,Term.holdsImp,
    Term.holdsEq,Term.valInt,← first,← second,← third]
  refine ⟨defaultValue _ _,?_,?_,?_,by simp⟩
  · intro eq
    simp only [read,Term.valGet,eq]
  · rcases defaultValue (p := p) (ρ := ρ) s s.left with inRange | bad
    · exact .inl inRange.2
    exact .inr bad
  intro eq
  simp only [read,Term.valGet,eq]

theorem rewritten (facts : ∀ h ∈ s.aliases n, h.holds p ρ) (t : Term) :
    (s.change n t).holds p ρ ↔ t.holds p ρ :=
  (Contextual.tests facts _).trans (Agreement.sameTruth facts t)

end Receipts.Digits.Triple
#print axioms Receipts.Digits.Triple.defaultValue
#print axioms Receipts.Digits.Triple.entailed
#print axioms Receipts.Digits.Triple.rewritten
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
