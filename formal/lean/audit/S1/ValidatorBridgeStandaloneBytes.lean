import ValidatorBridgeStandaloneCut

/-! One ordered, report-free decision from the original byte stream.
    Whole approval refuses any omitted function. A selected-function
    check exposes every omission and refuses those entries. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Standalone
open Schema Raw Raw.Full Interprocedural HostLive
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

open Replay (examine)
open Replay.Automatic (choose)

structure Audit where
  program : Schema.Program
  scope : Scope

def Audit.ids (a : Audit) := entries a.program a.scope
def Audit.omitted (a : Audit) := (bodies a.program).filter fun i => !a.ids.contains i

def inspect (bytes : List UInt8) (fuel : Nat) (whole : Bool) : Option Audit := do
  let p ← Goal.Subset.readCore bytes
  let a := Audit.mk p (choose p fuel)
  guard (!a.ids.isEmpty && (!whole || a.omitted.isEmpty))
  return a

structure Start where
  fn : Func
  control : Config Window
  store : Store

def Audit.beginAt (a : Audit) (fid : Nat) (args : List Full.Value) (b : Budget) :
    Option Start := do
  guard (0 < b.depth ∧ fid ∈ a.ids)
  let f ← a.program.fns[fid]?
  let c ← Raw.beginAt machine a.program fid
  let s ← Calls.prepare a.program f args
  return ⟨f,c,s⟩

variable {bytes : List UInt8} {fuel i : Nat} {whole : Bool} {a : Audit} {x : Start}
    {args : List Full.Value} {b : Budget}

theorem omitted (mem : i ∈ bodies a.program) : i ∈ a.omitted ↔ i ∉ a.ids := by
  simp [Audit.omitted,mem]

theorem source (ok : inspect bytes fuel whole = some a) :
    Raw.decodeAll bytes = some a.program ∧
    (∀ q, Raw.Represents bytes q ↔ q = a.program) ∧
    a.ids ≠ [] ∧ a.ids.Nodup ∧ a.ids.Sublist (bodies a.program) ∧
    Interprocedural.Closed a.program a.scope ∧
    (whole = true → a.omitted = []) ∧
    ∀ i ∈ a.ids, ∃ f, a.program.fns[i]? = some f ∧ f.body.isSome = true ∧
      Interprocedural.Safe a.program i f a.scope := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,
    List.isEmpty_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨p,read,_,⟨nonempty,full⟩,rfl⟩ := ok
  have read' := read
  rw [Goal.Subset.readExact] at read'
  have nd := Replay.Automatic.distinct p fuel
  obtain ⟨frames,run⟩ := Replay.Maximum.mapped (fun j mem => Replay.Automatic.ready (i := j) p fuel mem)
  have checked : Interprocedural.checked p fuel (choose p fuel) = true :=
    Replay.accepted (by
      change (!(Replay.Automatic.kept p fuel).isEmpty && decide (Replay.Automatic.kept p fuel).Nodup) = true
      change Replay.Automatic.kept p fuel ≠ [] at nonempty
      simp [nonempty,nd]) run
  have verified : Interprocedural.verify bytes fuel (choose p fuel) false = some p := by
    simp [Interprocedural.verify,read,checked,guard]
  obtain ⟨eq,_,closed,_,safe⟩ := Interprocedural.verified verified
  refine ⟨read',eq,nonempty,nd,Replay.Automatic.listed p fuel,closed,?_,safe⟩
  rintro rfl
  exact full.resolve_left (by decide)

theorem maximal (ok : inspect bytes fuel whole = some a) :
    i ∈ a.ids ↔ ∃ scope claim frames, i ∈ entries a.program scope ∧
      Replay.replay bytes fuel scope false claim = some (a.program,frames) := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,read,_,_,rfl⟩ := ok
  exact Replay.Automatic.available read

theorem complete {f : Func} {code : Block} (ok : inspect bytes fuel true = some a)
    (index : a.program.fns[i]? = some f) (body : f.body = some code) :
    Interprocedural.Safe a.program i f a.scope := by
  have mem := bodySlot.mpr ⟨f,code,index,body⟩
  obtain ⟨_,_,_,_,_,_,full,safe⟩ := source ok
  have selected : i ∈ a.ids := by
    apply Classical.byContradiction
    intro missing
    have bad := (omitted mem).mpr missing
    rw [full rfl] at bad
    contradiction
  obtain ⟨g,atSlot,_,valid⟩ := safe i selected
  cases Option.some.inj (atSlot.symm.trans index)
  exact valid

theorem through (ok : inspect bytes fuel whole = some a)
    (start : a.beginAt i args b = some x) :
    (∀ q, Raw.Represents bytes q ↔ q = a.program) ∧ i ∉ a.omitted ∧
    Calls.Begins a.program i args b x.fn x.control x.store ∧
    ∀ input, SafeAt a.program x.fn b x.control (Calls.boot x.fn i x.store b input) a.scope := by
  obtain ⟨_,unique,_,_,sub,closed,_⟩ := source ok
  simp only [Audit.beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at start
  obtain ⟨_,⟨depth,mem⟩,f,slot,c,first,s,prep,rfl⟩ := start
  have begun : Calls.Begins a.program i args b f c s :=
    ⟨depth,slot,first,by rw [← Raw.initial machine,first];rfl,prep⟩
  exact ⟨unique,fun bad => (omitted (sub.subset mem)).mp bad mem,begun,protect closed mem begun⟩

#print axioms source
#print axioms maximal
#print axioms complete
#print axioms through
end Makoto.S1.ValidatorBridge.Flow.Joins.Standalone
