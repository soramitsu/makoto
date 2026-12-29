import HostCryptoQuestions

/-! Read the reviewed declarations from the same decoded program as the
    four function bodies. Keep exact outcome signs, slice arguments and
    term order. The three intrinsic specification functions need no
    interpretation for any of these example questions. -/
namespace Makoto.S1.HostLive.StaticFlow.CryptoExamples
open Schema Raw Full Goal ExampleGoals
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private def byte : Spec → Option Nat
  | ⟨.Int s,.Int .U8,_⟩ => do
    let n ← s.toNat?
    guard (s = toString n ∧ n < 256)
    return n
  | _ => none

def bytes : Spec → Option (List Nat)
  | ⟨.Array values,.Array (.Int .U8) n,_⟩ => do
    guard (n = values.length)
    values.mapM byte
  | _ => none

def inputs : List ExampleArg → Option (List (List Nat × Option (List Nat))) :=
  List.mapM fun a => do
    let before ← bytes a.before
    match a.after with
    | some next => return (before,some (← bytes next))
    | none => return (before,none)

def arguments (i : Item) : List (List Nat × Option (List Nat)) :=
  if i.slot = 7 then [([],none),([1,2,3],none),([],none),([7],some [7])] else []

def output (i : Item) : Option Spec → Bool
  | some ⟨.Int s,.Int ty,_⟩ =>
    decide (s = toString i.status ∧ s.toInt? = some i.status ∧ ty = if i.slot = 7 then .I64 else .U8)
  | _ => false

def matchesItem (p : Schema.Program) (e : Schema.Example) (i : Item) : Bool :=
  decide (e.name.modName = "main" ∧ e.name.name = i.name ∧ e.callee = i.slot ∧ e.positive = i.positive) &&
  decide (inputs e.args = some (arguments i)) && output i e.outcome &&
  decide (questions p e = some (terms p i))

def replay (p : Schema.Program) : List Schema.Example → List Item → Bool
  | [],[] => true
  | e::es,i::is => matchesItem p e i && replay p es is
  | _,_ => false

def check (p : Schema.Program) : Bool :=
  p.lemmas.isEmpty && p.specFns.length == 3 && replay p p.examples items

def verify (p : Schema.Program) := VectorRows.verify p && SignRows.verify p && check p
def verifyBytes (bs : List UInt8) := (WindowRows.decode bs).any verify

def emitted (p : Schema.Program) (i : Item) : List (ExampleGoals.Kind × Term) :=
  (terms p i).map fun t => (.example,t)

structure Recorded (p : Schema.Program) (e : Schema.Example) (i : Item) : Prop where
  named : e.name.modName = "main" ∧ e.name.name = i.name
  callee : e.callee = i.slot
  positive : e.positive = i.positive
  given : inputs e.args = some (arguments i)
  proposed : ∃ s ty sp, e.outcome = some ⟨.Int s,.Int ty,sp⟩ ∧ s = toString i.status ∧
    s.toInt? = some i.status ∧ ty = if i.slot = 7 then .I64 else .U8
  generated : questions p e = some (terms p i)
  ordered : transcript p e = some (emitted p i)

inductive Matches (p : Schema.Program) : List Schema.Example → List Item → Prop where
  | nil : Matches p [] []
  | cons {e es i is} : Recorded p e i → Matches p es is → Matches p (e::es) (i::is)

structure Examples (p : Schema.Program) : Prop where
  noLemmas : p.lemmas = []
  slots : p.specFns.length = 3
  cases : Matches p p.examples items
  size : p.examples.length = 6
  ordered : p.examples.mapM (transcript p) = some (items.map (emitted p))
  count : (items.map (emitted p)).flatten.length = 14
  trueRows : ∀ [m : Meaning] (ρ : Valuation), ∀ r ∈ (items.map (emitted p)).flatten,
    @Term.holds m p r.2 ρ
  valid : ∀ [m : Meaning], @Scalar.Verified m p

structure Bundle (p : Schema.Program) : Prop where
  vectors : VectorRows.Bundle p
  sign : SignRows.Bundle p
  examples : Examples p

variable {p : Schema.Program} {e : Schema.Example} {i : Item}
  {es : List Schema.Example} {is : List Item}

theorem recorded (ok : matchesItem p e i = true) : Recorded p e i := by
  simp only [matchesItem,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨modName,tag,callee,positive⟩,given⟩,out⟩,made⟩ := ok
  refine ⟨⟨modName,tag⟩,callee,positive,given,?_,made,unchanged made⟩
  unfold output at out
  split at out <;> try contradiction
  rename_i eq
  exact ⟨_,_,_,eq,of_decide_eq_true out⟩

theorem aligned (done : replay p es is = true) : Matches p es is := by
  induction es generalizing is with
  | nil => cases is <;> first | constructor | contradiction
  | cons x xs ih =>
    cases is with
    | nil => contradiction
    | cons y ys =>
      rw [replay,Bool.and_eq_true] at done
      exact .cons (recorded done.1) (ih done.2)

theorem Matches.length_eq (all : Matches p es is) : es.length = is.length := by
  induction all with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem inOrder (all : Matches p es is) :
    es.mapM (transcript p) = some (is.map (emitted p)) := by
  induction all with
  | nil => rfl
  | cons hit _ ih => simp [List.mapM_cons,hit.ordered,ih]

private theorem found (all : Matches p es is) (mem : e ∈ es) :
    ∃ i ∈ is, Recorded p e i := by
  induction all with
  | nil => contradiction
  | cons hit _ ih =>
    rcases List.mem_cons.mp mem with rfl | inside
    · exact ⟨_,List.mem_cons_self ..,hit⟩
    · obtain ⟨j,prior,yes⟩ := ih inside
      exact ⟨j,.tail _ prior,yes⟩

theorem examples (ok : check p = true) : Examples p := by
  simp only [check,Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq] at ok
  obtain ⟨⟨lemmas,slots⟩,done⟩ := ok
  have all := aligned done
  refine ⟨lemmas,slots,all,all.length_eq,inOrder all,by rfl,?_,?_⟩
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

theorem verified (ok : verify p = true) : Bundle p := by
  simp only [verify,Bool.and_eq_true] at ok
  exact ⟨VectorRows.verified ok.1.1,SignRows.verified ok.1.2,examples ok.2⟩

theorem checked {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧ Bundle p := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  exact ⟨p,decoded,uniqueAt decoded,verified yes⟩

#print axioms checked
end Makoto.S1.HostLive.StaticFlow.CryptoExamples
