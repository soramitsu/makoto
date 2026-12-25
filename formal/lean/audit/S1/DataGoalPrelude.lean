import DataGoalTerm
import Makoto.Prelude
import Makoto.V2

/-! The operations that the obligations take from Makoto's Lean files have the
    meaning of its definitions. The other operators are those of Lean. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [Meaning]

variable {p : Program} {ρ : Valuation} {a b i v : Term} {w n : Nat} {sg q : Bool} {ty : Ty}

theorem asPow : (Term.pow a).val p ρ = .int (pow2 (a.val p ρ).num) := rfl
theorem asAnd : (Term.word .band w sg a b).val p ρ = .int (band w sg (a.val p ρ).num (b.val p ρ).num) := rfl
theorem asOr : (Term.word .bor w sg a b).val p ρ = .int (bor w sg (a.val p ρ).num (b.val p ρ).num) := rfl
theorem asXor : (Term.word .bxor w sg a b).val p ρ = .int (bxor w sg (a.val p ρ).num (b.val p ρ).num) := rfl
theorem asTest : (Term.test q a).val p ρ = .bool (toBool (a.holds p ρ)) := rfl

/-! Sequences are the parts of a list value. -/

theorem asLen : (Term.len a).val p ρ = .int (Seq.len (a.val p ρ).children) := rfl
theorem asGet : (Term.get ty a i).val p ρ = @Seq.get Image ⟨default p ty⟩ (a.val p ρ).children (i.val p ρ).num := by
  simp only [Term.valGet,nth,Seq.get,List.getD]
theorem asUpdate : (Term.set q a i v).val p ρ = .node .list (Seq.update (a.val p ρ).children (i.val p ρ).num (v.val p ρ)) := by
  simp only [Term.valSet,replace,Seq.update]
theorem asPart : (Term.part a i v).val p ρ = .node .list (Seq.subrange (a.val p ρ).children (i.val p ρ).num (v.val p ρ).num) := by
  simp only [Term.valPart,slice,Seq.subrange]
/-- The same operation when a loan of an element ends. -/
theorem asWriteBack : (Term.set q a i v).val p ρ = .node .list (V2.list_set (a.val p ρ).children (i.val p ρ).num (v.val p ρ)) := asUpdate
theorem asFill : (Term.fill n a).val p ρ = .node .list (List.replicate n (a.val p ρ)) := rfl

/-! An `Option` value as one of Lean. -/

def optional : Image → Option Image
  | .node .some xs => xs[0]?
  | _ => none

theorem asIsSome (good : Fit p q (.Option ty) (a.val p ρ)) : (Term.isSome a).val p ρ = .bool (optional (a.val p ρ)).isSome := by
  rw [Term.valIsSome]
  generalize a.val p ρ = d at good
  cases good <;> rfl
theorem asGetD (good : Fit p q (.Option ty) (a.val p ρ)) :
    (Term.payload (.Option ty) 1 0 a).val p ρ = (optional (a.val p ρ)).getD (default p ty) := by
  rw [Term.valPayload,show payloadType p (.Option ty) 1 0 = ty from rfl]
  generalize a.val p ρ = d at good
  cases good <;> rfl

#print axioms asXor
#print axioms asTest
#print axioms asGet
#print axioms asUpdate
#print axioms asPart
#print axioms asWriteBack
#print axioms asIsSome
#print axioms asGetD
end Makoto.S1.Raw.Full.Goal
