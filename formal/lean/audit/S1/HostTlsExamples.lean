import HostTlsQuestions
import HostWindowRows

/-! Match names, typed arguments, outcomes and ordered questions against
    the very same program. Keep an excluded outcome's input obligations. -/
namespace Makoto.S1.HostLive.StaticFlow.TlsExamples
open Schema Raw Full Goal ExampleGoals
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def Input.slot : Input → Nat
  | .size _ => 5
  | .credential => 6
  | .upgrade => 7
  | .serve => 8

def Input.result : Input → IntTy
  | .serve => .U8
  | _ => .I64

inductive Datum where
  | number (t : IntTy) (z : Int)
  | bytes (xs : List Nat)
  deriving DecidableEq

def arguments : Input → List (Datum × Option Datum)
  | .size n => [(.number .I64 n,none),(.number .Usize 32,none)]
  | .credential => [(.bytes [65],none),(.bytes [],some (.bytes []))]
  | .upgrade => [(.number .I64 1,none),(.number .U8 86,none),(.bytes [65],none)]
  | .serve => [(.number .U8 83,none)]

private def octet : Spec → Option Nat
  | ⟨.Int s,.Int .U8,_⟩ => do
    let n ← s.toNat?
    guard (s = toString n ∧ n < 256)
    return n
  | _ => none

def read : Spec → Option Datum
  | ⟨.Int s,.Int t,_⟩ => do
    let z ← s.toInt?
    guard (s = toString z)
    return .number t z
  | ⟨.Array xs,.Array (.Int .U8) n,_⟩ => do
    guard (n = xs.length)
    return .bytes (← xs.mapM octet)
  | _ => none

def inputs : List ExampleArg → Option (List (Datum × Option Datum)) :=
  List.mapM fun a => do
    let before ← read a.before
    match a.after with
    | some next => return (before,some (← read next))
    | none => return (before,none)

def matchesItem (p : Schema.Program) (e : Schema.Example) (i : Item) : Bool :=
  decide (e.name.modName = "main" ∧ e.name.name = i.name ∧
    e.callee = i.input.slot ∧ e.positive = i.positive ∧
    inputs e.args = some (arguments i.input) ∧
    e.outcome.bind read = some (.number i.input.result i.status) ∧
    questions p e = some (terms p i))

def replay (p : Schema.Program) : List Schema.Example → List Item → Bool
  | [],[] => true
  | e::es,i::is => matchesItem p e i && replay p es is
  | _,_ => false

def verify (p : Schema.Program) : Bool :=
  p.package == "tls" && p.lemmas.isEmpty && p.specFns.isEmpty && replay p p.examples items

def verifyBytes (bs : List UInt8) := (WindowRows.decode bs).any verify

def emitted (p : Schema.Program) (i : Item) : List (ExampleGoals.Kind × Term) :=
  (terms p i).map fun t => (.example,t)

structure Recorded (p : Schema.Program) (e : Schema.Example) (i : Item) : Prop where
  named : e.name.modName = "main" ∧ e.name.name = i.name
  callee : e.callee = i.input.slot
  positive : e.positive = i.positive
  given : inputs e.args = some (arguments i.input)
  proposed : e.outcome.bind read = some (.number i.input.result i.status)
  generated : questions p e = some (terms p i)
  ordered : transcript p e = some (emitted p i)

inductive Matches (p : Schema.Program) : List Schema.Example → List Item → Prop where
  | nil : Matches p [] []
  | cons {e es i is} : Recorded p e i → Matches p es is → Matches p (e::es) (i::is)

structure Examples (p : Schema.Program) : Prop where
  package : p.package = "tls"
  noLemmas : p.lemmas = []
  noSpecs : p.specFns = []
  cases : Matches p p.examples items
  size : p.examples.length = 10
  ordered : p.examples.mapM (transcript p) = some (items.map (emitted p))
  count : (items.map (emitted p)).flatten.length = 20
  trueRows : ∀ [m : Meaning] (ρ : Valuation), ∀ r ∈ (items.map (emitted p)).flatten,
    @Term.holds m p r.2 ρ
  valid : ∀ [m : Meaning], @Scalar.Verified m p

variable {p : Schema.Program} {e : Schema.Example} {i : Item}
  {es : List Schema.Example} {is : List Item}

theorem recorded (ok : matchesItem p e i = true) : Recorded p e i := by
  unfold matchesItem at ok
  obtain ⟨modName,tag,callee,positive,given,out,made⟩ := of_decide_eq_true ok
  exact ⟨⟨modName,tag⟩,callee,positive,given,out,made,unchanged made⟩

theorem aligned (done : replay p es is = true) : Matches p es is := by
  induction es generalizing is with
  | nil => cases is <;> first | constructor | contradiction
  | cons x xs ih =>
    cases is with
    | nil => contradiction
    | cons y ys =>
      rw [replay,Bool.and_eq_true] at done
      exact .cons (recorded done.1) (ih done.2)

private theorem alignedList (all : Matches p es is) :
    es.length = is.length ∧ es.mapM (transcript p) = some (is.map (emitted p)) := by
  induction all with
  | nil => exact ⟨rfl,rfl⟩
  | cons hit _ ih => simp [List.mapM_cons,hit.ordered,ih.1,ih.2]

private theorem found (all : Matches p es is) (mem : e ∈ es) :
    ∃ i ∈ is, Recorded p e i := by
  induction all with
  | nil => contradiction
  | cons hit _ ih =>
    rcases List.mem_cons.mp mem with rfl | inside
    · exact ⟨_,List.mem_cons_self ..,hit⟩
    · obtain ⟨j,prior,yes⟩ := ih inside
      exact ⟨j,.tail _ prior,yes⟩

theorem verified (ok : verify p = true) : Examples p := by
  simp only [verify,Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq] at ok
  obtain ⟨⟨⟨pkg,lemmas⟩,specs⟩,done⟩ := ok
  have all := aligned done
  obtain ⟨size,order⟩ := alignedList all
  refine ⟨pkg,lemmas,specs,all,size,order,by rfl,?_,?_⟩
  · intro m ρ r mem
    obtain ⟨part,source,inside⟩ := List.mem_flatten.mp mem
    obtain ⟨item,atItem,rfl⟩ := List.mem_map.mp source
    obtain ⟨t,member,rfl⟩ := List.mem_map.mp inside
    exact holds atItem t member
  · intro m x mem
    obtain ⟨item,atItem,row⟩ := found all mem
    have made := row.generated
    rw [questions] at made
    obtain ⟨q,gen,eq⟩ := Option.map_eq_some_iff.mp made
    refine ⟨q,gen,fun ρ => ?_⟩
    rw [← Scalar.sign gen,← ExampleGoals.meaning,eq]
    exact holds atItem

theorem checked {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧ Examples p := by
  obtain ⟨p,readCore,yes⟩ := (Option.any_eq_true ..).mp ok
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using readCore
  exact ⟨p,decoded,uniqueAt decoded,verified yes⟩

#print axioms checked
end Makoto.S1.HostLive.StaticFlow.TlsExamples
