import HostMixedReceiptContextual

/-! The field pass is restricted to actual integer components of
    typed records. Reconstruct only positive record equalities, taking
    account of constructor values and the selected update at its actual
    field index. Compare native_proof/records.rs. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Fields

def declared (vs : List Var) (id ty : Nat) : Bool :=
  vs.any fun x => decide (x.id = id ∧ x.ty = .Struct ty)

def scalar : Schema.Ty → Bool
  | .Int _ | .MathInt => true
  | _ => false

def observes (p : Schema.Program) (vs : List Var) : Term → Bool
  | .field ty j (.var (.free id (.Struct k))) =>
    decide (ty = k) && declared vs id ty &&
      match p.types[ty]? with
      | some (.Struct d) => d.fields[j]?.any (fun f => scalar f.ty)
      | _ => false
  | _ => false

def Appropriate (p : Schema.Program) (ρ : Valuation) (vs : List Var) :=
  ∀ v ∈ vs, Fit p false v.ty (ρ v.name)

variable {p : Schema.Program} {ρ : Valuation} {vs : List Var} {id ty : Nat}

theorem layout (typed : Appropriate p ρ vs) (hit : declared vs id ty = true) :
    ∃ (d : Schema.StructDef) (xs : List Image), p.types[ty]? = some (.Struct d) ∧ ρ (.free id (.Struct ty)) = .node .record xs ∧
      xs.length = d.fields.length ∧
      ∀ (j : Nat) (x : Image) (f : Schema.FieldDef), xs[j]? = some x → d.fields[j]? = some f → Fit p false f.ty x := by
  simp only [declared,List.any_eq_true,decide_eq_true_eq] at hit
  obtain ⟨v,mem,name,type⟩ := hit
  have fit := typed v mem
  rw [Var.name,name,type] at fit
  generalize raw : ρ (.free id (.Struct ty)) = r at fit
  cases fit with
  | record found len all => exact ⟨_,_,found,rfl,len,all⟩

theorem numeric {t : Schema.Ty} {x : Image} (fit : Fit p false t x)
    (yes : scalar t = true) : Fit p false .MathInt x := by
  cases fit <;> try contradiction
  all_goals exact .math

theorem valid [Meaning] (typed : Appropriate p ρ vs) {t : Term} (yes : observes p vs t = true) :
    Fit p false .MathInt (t.val p ρ) := by
  unfold observes at yes
  split at yes <;> try contradiction
  rename_i ty j id k
  simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨rfl,known⟩,field⟩ := yes
  obtain ⟨d,xs,found,value,len,all⟩ := layout typed known
  simp only [found,Option.any_eq_true] at field
  obtain ⟨f,index,number⟩ := field
  have lo : j < xs.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp index).choose
  have item := List.getElem?_eq_getElem lo
  simp only [Term.valField,Term.valVar,value,Image.childrenNode,item,Option.getD_some]
  exact numeric (all j _ _ item index) number

end Receipts.Fields

#print axioms Receipts.Fields.layout
#print axioms Receipts.Fields.numeric
#print axioms Receipts.Fields.valid
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
