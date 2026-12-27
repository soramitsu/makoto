import DataScalarExamples
import DataExampleTranscript
import HostWindowRows

/-! The two selection examples propose true on byte 1 and exclude
    true on byte 0. Prove all four regenerated questions, including
    the input condition of the negative example. -/
namespace Makoto.S1.HostLive.StaticFlow.GateExamples
open Schema Raw Full Goal ExampleGoals
set_option autoImplicit false
set_option maxHeartbeats 3000000

def outcome (z : Int) (positive : Bool) : Term :=
  let post := Term.bin .iff (.bin .eq .yes .yes) (.bin .ne (.int z) (.int 0))
  if positive then post else post.not

def rows (z : Int) (positive : Bool) := [(Term.int z).range .U8,outcome z positive]

def emitted (z : Int) (positive : Bool) : List (ExampleGoals.Kind × Term) :=
  (rows z positive).map fun t => (.example,t)

def literal (x : Schema.Example) (z : Int) : Bool :=
  match x.args,x.outcome with
  | [⟨⟨.Int s,.Int .U8,_⟩,none⟩],some ⟨.Bool true,.Bool,_⟩ =>
    decide (s.toInt? = some z ∧ s = toString z)
  | _,_ => false

def row (p : Schema.Program) (x : Schema.Example) (name : String) (z : Int) (sign : Bool) : Bool :=
  decide (x.name.modName = "selection" ∧ x.name.name = name ∧ x.callee = 8 ∧ x.positive = sign) &&
  literal x z && decide (questions p x = some (rows z sign))

def verify (p : Schema.Program) : Bool :=
  p.package == "gate" && Scalar.declarations p && match p.examples with
  | [a,b] => row p a "@example1" 1 true && row p b "@example2" 0 false
  | _ => false

def verifyBytes (bs : List UInt8) : Bool := (WindowRows.decode bs).any verify

structure Row (p : Schema.Program) (x : Schema.Example) (name : String) (z : Int) (sign : Bool) : Prop where
  named : x.name.modName = "selection" ∧ x.name.name = name
  callee : x.callee = 8
  positive : x.positive = sign
  given : ∃ a b s, x.args = [⟨⟨.Int s,.Int .U8,a⟩,none⟩] ∧ x.outcome = some ⟨.Bool true,.Bool,b⟩ ∧
    s.toInt? = some z ∧ s = toString z
  generated : questions p x = some (rows z sign)
  ordered : transcript p x = some (emitted z sign)
  holds : ∀ [m : Meaning] (ρ : Valuation), ∀ t ∈ rows z sign, @Term.holds m p t ρ

structure Examples (p : Schema.Program) : Prop where
  package : p.package = "gate"
  noSpecs : p.specFns = []
  noLemmas : p.lemmas = []
  valid : ∀ [m : Meaning], @Scalar.Verified m p
  cases : ∃ a b, p.examples = [a,b] ∧ Row p a "@example1" 1 true ∧ Row p b "@example2" 0 false
  ordered : p.examples.mapM (transcript p) = some [emitted 1 true,emitted 0 false]
  count : [emitted 1 true,emitted 0 false].flatten.length = 4

variable {p : Schema.Program} {x : Schema.Example} {name : String} {z : Int} {sign : Bool}

private theorem recorded (ok : row p x name z sign = true) (mem : x ∈ p.examples)
    (all : ∀ [m : Meaning], @Scalar.Verified m p) : Row p x name z sign := by
  simp only [row,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨modName,tag,callee,positive⟩,lit⟩,made⟩ := ok
  refine ⟨⟨modName,tag⟩,callee,positive,?_,made,unchanged made,?_⟩
  · unfold literal at lit
    split at lit <;> try contradiction
    rename_i args result
    exact ⟨_,_,_,args,result,of_decide_eq_true lit⟩
  · intro m ρ
    obtain ⟨q,gen,truth⟩ := all x mem
    rw [questions,gen,Option.map_some,Option.some.injEq] at made
    rw [← made,ExampleGoals.meaning,Scalar.sign gen]
    exact truth ρ

theorem verified (ok : verify p = true) : Examples p := by
  simp only [verify,Scalar.declarations,Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq] at ok
  obtain ⟨⟨pkg,⟨specs,lemmas⟩,all⟩,two⟩ := ok
  have valid : ∀ [m : Meaning], @Scalar.Verified m p := fun {_} => Scalar.verified all
  split at two <;> try contradiction
  rename_i a b eq
  rw [Bool.and_eq_true] at two
  have x := recorded two.1 (by simp [eq]) valid
  have y := recorded two.2 (by simp [eq]) valid
  exact ⟨pkg,specs,lemmas,valid,⟨a,b,eq,x,y⟩,by simp [eq,List.mapM_cons,x.ordered,y.ordered],rfl⟩

theorem checked {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧ Examples p := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  exact ⟨p,decoded,uniqueAt decoded,verified yes⟩

theorem Row.meaning (hit : Row p x name z sign) :
    Data.inRange .U8 z = true ∧ (x.positive = true ↔ z ≠ 0) := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  have valid := hit.holds (fun _ => .unit)
  have bound := valid ((Term.int z).range .U8) (by simp [rows])
  have result := valid (outcome z sign) (by simp [rows])
  refine ⟨rangeHolds.mp bound,?_⟩
  rw [hit.positive]
  cases sign <;> simp [outcome,Image.int] at result <;> simp [result]

#print axioms checked
#print axioms Row.meaning
end Makoto.S1.HostLive.StaticFlow.GateExamples
