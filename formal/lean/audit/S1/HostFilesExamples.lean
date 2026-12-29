import HostFilesExpected
import HostFilesMainRows
import DataScalarExamples
import DataExampleTranscript

/-! The two Files declarations give four questions. Preserve the order of
    examples and the order inside each declaration. Only the conclusion
    of the second example is negated. Match both to the machine return. -/
namespace Makoto.S1.HostLive.StaticFlow.FilesExamples
open Schema Raw Full Goal ExampleGoals FilesRows.Expected
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def bounds (z : Int) : Term :=
  .bin .and (.bin .le (.int 0) (.int z)) (.bin .le (.int z) (.int 255))

def outcome (z : Int) (positive : Bool) : Term :=
  let eq := Term.bin .iff (.bin .eq .yes .yes) (.bin .eq (.int z) (.int 37))
  if positive then eq else eq.not

def rows (z : Int) (positive : Bool) := [bounds z,outcome z positive]

def literal (x : Schema.Example) (z : Int) : Bool :=
  match x.args,x.outcome with
  | [⟨⟨.Int s,.Int .U8,_⟩,none⟩],some ⟨.Bool true,.Bool,_⟩ =>
    decide (s.toInt? = some z ∧ s = toString z)
  | _,_ => false

def row (p : Schema.Program) (x : Schema.Example) (name : String) (z : Int) (sign : Bool) : Bool :=
  decide (x.name.modName = "main" ∧ x.name.name = name ∧ x.callee = 5 ∧ x.positive = sign) &&
  literal x z && decide (questions p x = some (rows z sign))

def check (p : Schema.Program) : Bool :=
  Scalar.declarations p && match p.examples with
  | [a,b] => row p a "@example1" 37 true && row p b "@example2" 7 false
  | _ => false

def verify (p : Schema.Program) : Bool :=
  FilesMainRows.verify p && FilesRows.Expected.check p && check p

def verifyBytes (bs : List UInt8) : Bool := (WindowRows.decode bs).any verify

structure Row (p : Schema.Program) (x : Schema.Example) (name : String) (z : Int) (sign : Bool) : Prop where
  named : x.name.modName = "main" ∧ x.name.name = name
  callee : x.callee = 5
  positive : x.positive = sign
  given : ∃ a b s, x.args = [⟨⟨.Int s,.Int .U8,a⟩,none⟩] ∧ x.outcome = some ⟨.Bool true,.Bool,b⟩ ∧
    s.toInt? = some z ∧ s = toString z
  generated : questions p x = some (rows z sign)
  ordered : transcript p x = some [(.example,bounds z),(.example,outcome z sign)]
  holds : ∀ [m : Meaning] (ρ : Valuation), ∀ t ∈ rows z sign, @Term.holds m p t ρ

structure Examples (p : Schema.Program) : Prop where
  noSpecs : p.specFns = []
  noLemmas : p.lemmas = []
  valid : ∀ [m : Meaning], @Scalar.Verified m p
  cases : ∃ a b, p.examples = [a,b] ∧ Row p a "@example1" 37 true ∧ Row p b "@example2" 7 false

structure Bundle (p : Schema.Program) : Prop where
  main : FilesMainRows.Bundle p
  expected : FilesRows.Expected.check p = true
  examples : Examples p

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

theorem examples (ok : check p = true) : Examples p := by
  simp only [check,Scalar.declarations,Bool.and_eq_true,List.isEmpty_iff] at ok
  obtain ⟨⟨⟨specs,lemmas⟩,all⟩,two⟩ := ok
  have valid : ∀ [m : Meaning], @Scalar.Verified m p := fun {_} => Scalar.verified all
  refine ⟨specs,lemmas,valid,?_⟩
  split at two <;> try contradiction
  rename_i a b eq
  rw [Bool.and_eq_true] at two
  exact ⟨a,b,eq,recorded two.1 (by simp [eq]) valid,recorded two.2 (by simp [eq]) valid⟩

theorem verified (ok : verify p = true) : Bundle p := by
  simp only [verify,Bool.and_eq_true] at ok
  exact ⟨FilesMainRows.verified ok.1.1,ok.1.2,examples ok.2⟩

theorem checked {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧ Bundle p := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  exact ⟨p,decoded,uniqueAt decoded,verified yes⟩

theorem Row.meaning (hit : Row p x name z sign) :
    Data.inRange .U8 z = true ∧ (x.positive = true ↔ z = 37) := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  have valid := hit.holds (fun _ => .unit)
  have bound := valid (bounds z) (by simp [rows])
  have result := valid (outcome z sign) (by simp [rows])
  constructor
  · simp [bounds,Image.int,Image.num] at bound
    change decide (0 ≤ z ∧ z < 256) = true
    exact decide_eq_true (by omega)
  · rw [hit.positive]
    cases sign <;> simp [outcome,Image.int] at result <;> simp [result]

theorem Row.returned {v : Full.Value} (hit : Row p x name z sign)
    (ok : expectedResult [number z .U8] v) : v = bit true ↔ x.positive = true := by
  obtain ⟨k,same,_,rfl⟩ := ok
  simp only [List.cons.injEq,number,Value.node.injEq,Full.Kind.number.injEq,and_true] at same
  rw [hit.meaning.2,same]
  simp [bit]

theorem Row.admissible {f : Func} (hit : Row p x name z sign) (bundle : Bundle p)
    (idx : p.fns[5]? = some f) : Static.Admissible p f [number z .U8] := by
  obtain ⟨g,code,qs,target⟩ := bundle.main.files.leaf
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  have leaf := target
  have same := leaf.fn
  rw [idx] at same
  cases same
  have checked := bundle.expected
  simp only [FilesRows.Expected.check,idx,Option.any_some,Bool.and_eq_true,Option.any_eq_true,
    decide_eq_true_eq] at checked
  obtain ⟨d,local',ty⟩ := checked.2.1.1.1.1
  refine ⟨by simp [leaf.params],?_,?_,?_⟩
  · rintro (_|i) v decl atArg atLocal
    · rw [local'] at atLocal
      cases atLocal
      simp only [List.getElem?_cons_zero,Option.some.injEq] at atArg
      rw [← atArg,ty]
      exact Static.hasFits (by rfl) (.number hit.meaning.1)
    · simp at atArg
  · simp [number,Full.Value.live,Full.Value.every,filled]
  · simp [number,Full.Value.owners,Full.Kind.owns]

theorem Row.runs (hit : Row p x name z sign) (bundle : Bundle p)
    (input : Calls.Oracle) (obs : Machine.Obs) (w : Effects.World) (b : Raw.Budget)
    (depth : 0 < b.depth) (limit : Bool) (n : Nat)
    (enough : limit = false → 1 ≤ b.depth ∧ 2 ≤ b.steps ∧ 24 ≤ n) :
    Machine.VC.satisfies p x.callee [number z .U8] input obs w b n limit
      (fun _ _ _ _ _ v => expectedResult [number z .U8] v ∧ (v = bit true ↔ x.positive = true)) := by
  obtain ⟨g,code,qs,target⟩ := bundle.main.files.leaf
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  have leaf := target
  have sat := FilesRows.Expected.runs bundle.main.files bundle.expected leaf.fn
    (hit.admissible bundle leaf.fn) input obs w b depth limit n enough
  rw [hit.callee]
  obtain ⟨positive,f,c,s,slot,start,prep,run⟩ := sat
  refine ⟨positive,f,c,s,slot,start,prep,fun tape => ?_⟩
  specialize run tape
  dsimp only at run ⊢
  split at run
  · exact run
  · exact ⟨run.1,run.2,hit.returned run.2⟩

#print axioms checked
#print axioms Row.returned
#print axioms Row.runs
end Makoto.S1.HostLive.StaticFlow.FilesExamples
