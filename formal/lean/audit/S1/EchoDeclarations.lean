import EchoSpecs
import EchoExamplePort

/-! Pin the fourteen Echo declarations and check all questions in the
    original transcripts, including refinements of both states in each
    mutable record example. A negative case negates only the postcondition. -/
namespace Makoto.S1.Raw.Full.Goal.EchoDeclarations
open Schema ExampleGoals
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

inductive Datum where
  | number (ty : IntTy) (n : Int)
  | bytes (xs : List Int)
  | status
  | pair (r s : Int)
  | port (n : Int)
  deriving DecidableEq

private def numeral (s : String) : Option Int := do
  let n ← s.toInt?
  guard (s = toString n)
  return n

private def byte : Spec → Option Int
  | ⟨.Int s,.Int .U8,_⟩ => do
    let n ← numeral s
    guard (0 ≤ n ∧ n ≤ 255)
    return n
  | _ => none

def datum : Spec → Option Datum
  | ⟨.Int s,.Int t,_⟩ => do return .number t (← numeral s)
  | ⟨.Array xs,.Array (.Int .U8) n,_⟩ => do
    guard (n = xs.length)
    return .bytes (← xs.mapM byte)
  | ⟨.Struct 0 [⟨.Int "0",.Int .Usize,_⟩,⟨.Int "0",.Int .Usize,_⟩,⟨.Int "0",.Int .I64,_⟩],
      .Struct 0,_⟩ => some .status
  | ⟨.Coerce ⟨.Struct 1 [⟨.Int r,.Int .U64,_⟩,⟨.Int s,.Int .U64,_⟩],.Struct 1,_⟩,
      .Refined 2,_⟩ => do return .pair (← numeral r) (← numeral s)
  | ⟨.Some ⟨.Int s,.Int .U16,_⟩,.Option (.Int .U16),_⟩ => do return .port (← numeral s)
  | _ => none

structure Item where
  moduleName : String
  name : String
  slot : Nat
  positive : Bool
  inputs : List (Datum × Option Datum)
  outcome : Option Datum
  deriving DecidableEq

def item (e : Schema.Example) : Option Item := do
  let xs ← e.args.mapM fun a => do return (← datum a.before,← a.after.mapM datum)
  return ⟨e.name.modName,e.name.name,e.callee,e.positive,xs,← e.outcome.mapM datum⟩

def send (name : String) (positive : Bool) (n : Int) : Item :=
  ⟨"main",name,5,positive,[(.number .I64 0,none),(.bytes [],none),(.number .Usize 0,none),
    (.status,some .status)],some (.number .Usize n)⟩

def update (name : String) (positive : Bool) (s : Int) : Item :=
  ⟨"echo",name,16,positive,[(.pair 1 1,some (.pair 4 s)),(.number .U64 3,none),
    (.number .U64 2,none)],none⟩

def frame (name : String) (positive : Bool) (xs : List Int) (n out : Int) : Item :=
  ⟨"lines",name,20,positive,[(.bytes xs,none),(.number .Usize n,none)],some (.number .Usize out)⟩

def items : List Item :=
  let top := 18446744073709551615
  [send "@example1" true 0,send "@example2" false 1,
   ⟨"echo","@example1",15,true,[],some (.pair 0 0)⟩,
   ⟨"echo","@example2",15,false,[],some (.pair 1 0)⟩,
   update "@example3" true 3,update "@example4" false 4,
   ⟨"echo","@example5",17,true,[(.bytes [55,48,48,55],none)],some (.port 7007)⟩,
   ⟨"echo","@example6",17,false,[(.bytes [55,48,48,55],none)],some (.port 0)⟩,
   frame "@example1" true [97,10,98] 2 2,frame "@example2" true [10,10] 2 1,
   frame "@example3" true [97] 2 0,frame "@example4" true [97,10] 1 top,
   frame "@example5" true [] 0 top,frame "@example6" false [97,10] 1 2]

abbrev Row := ExampleGoals.Kind × Term
abbrev Groups := List (List Row)

def tags (x : Item) : List ExampleGoals.Kind :=
  match x.slot with
  | 5 => List.replicate 4 .example
  | 15 => [.refinement,.example,.example]
  | 16 => [.refinement,.refinement,.example,.example,.example]
  | _ => [.example,.example]

def replay (p : Program) (gs : Groups) : Bool :=
  decide (gs.map (List.map Prod.fst) = items.map tags) && gs.flatten.length == 40 &&
    gs.flatten.all (fun r => EchoExamples.accepts p r.2)

def verify (p : Program) : Bool :=
  EchoSpecs.verify p && p.lemmas.isEmpty && p.examples.length == 14 &&
    decide (p.examples.mapM item = some items) && (p.examples.mapM (transcript p)).any (replay p)

def verifyBytes (bs : List UInt8) := (EchoModel.decode bs).any verify

structure Examples (p : Program) (gs : Groups) : Prop where
  count : p.examples.length = 14
  original : p.examples.mapM item = some items
  generated : p.examples.mapM (transcript p) = some gs
  ordered : gs.map (List.map Prod.fst) = items.map tags
  size : gs.flatten.length = 40
  valid : ∀ [m : Meaning], EchoModel.Exact m → ∀ (ρ : Valuation) r, r ∈ gs.flatten → @Term.holds m p r.2 ρ

structure Bundle (p : Program) : Prop where
  specs : EchoSpecs.Bundle p
  noLemmas : p.lemmas = []
  examples : ∃ gs, Examples p gs

variable {p : Program}

theorem verified (ok : verify p = true) : Bundle p := by
  simp only [verify,replay,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,
    beq_iff_eq,Option.any_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨specs,empty⟩,count⟩,original⟩,gs,made,⟨ordered,size⟩,valid⟩ := ok
  exact ⟨EchoSpecs.verified specs,empty,gs,count,original,made,ordered,size,
    fun {_} model _ _ mem => EchoExamples.valid model (valid _ mem)⟩

theorem Bundle.contracts [m : Meaning] (ok : Bundle p) (laws : Follows p m)
    {e : Schema.Example} (mem : e ∈ p.examples) (ρ : Valuation) :
    ∃ ds q, prepare p e = some (ds,q) ∧ (∀ d ∈ ds, d.2.holds p ρ) ∧
      (∀ t ∈ q.wellFormed, t.holds p ρ) ∧ (∀ t ∈ q.requires, t.holds p ρ) ∧
      ((∀ t ∈ q.ensures, t.holds p ρ) ↔ e.positive = true) := by
  obtain ⟨_,rows⟩ := ok.examples
  obtain ⟨_,inside,made⟩ := Static.mapped rows.generated e mem
  obtain ⟨ds,q,plan,iff⟩ := transcriptMeaning (ρ := ρ) made
  exact ⟨ds,q,plan,iff.mp fun r h => rows.valid (ok.specs.exactModel m laws) ρ r
    (List.mem_flatten.mpr ⟨_,inside,h⟩)⟩

theorem checked {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧ Bundle p := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  have decoded : decodeAll bs = some p := by
    simpa only [EchoModel.decode,decodeAll,decodeAt,packQuickEq] using read
  exact ⟨p,decoded,uniqueAt decoded,verified yes⟩

#print axioms checked
#print axioms Bundle.contracts
end Makoto.S1.Raw.Full.Goal.EchoDeclarations
