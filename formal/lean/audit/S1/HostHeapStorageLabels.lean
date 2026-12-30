import HostHeapUnwindSafety
import HostHeapVecArguments

/-! Track the backing-name condition at every value node. A move
    transfers the property to the destination. Switch binding
    preserves it for selected payloads, including nested vectors. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Storage
open Early (Fits Exits Back)
open Unwind (Jump Result Scan merged joined result Allowed)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def Valid (s : Store) := s.every label = true
abbrev Named {obs : Obs} (s : Memory obs) := Valid s.host.calls.live.store

variable {s t : Store} {x : Full.Value} {o : Schema.Operand} {ps : List Schema.Pattern}
    {xs : List Part} {q : Schema.Pattern} {d i : Nat}

theorem operand (ok : Valid s) (got : readOperand s o = some (x,t)) :
    x.every label = true ∧ Valid t := by
  cases o with
  | Const c =>
    simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at got
    obtain ⟨v,found,rfl,rfl⟩ := got
    refine ⟨?_,ok⟩
    cases c with
    | Unit => cases found;simp [Full.unit,Full.Value.every,label]
    | Bool b => cases found;simp [Full.bit,Full.Value.every,label]
    | Int n t =>
      simp only [constant,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at found
      obtain ⟨_,_,_,_,rfl⟩ := found
      simp [number,Full.Value.every,label]
    | Bytes => contradiction
  | Copy i =>
    simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at got
    obtain ⟨_,read,_,_,rfl,rfl⟩ := got
    exact ⟨loadEvery ok read,ok⟩
  | Move i =>
    simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at got
    obtain ⟨_,read,_,set,rfl,rfl⟩ := got
    exact ⟨loadEvery ok read,replaceEvery ok (by simp [Full.empty,Full.Value.every,label]) set⟩

def Pieces (xs : List Part) := ∀ y ∈ xs, y.2.every label = true

theorem pieces (ok : x.every label = true) (made : parts q x = some xs) : Pieces xs := by
  unfold parts at made
  split at made
  · cases made
    simp [Pieces,Full.Value.every] at ok ⊢
    exact ok.2
  · split at made <;> try contradiction
    cases made
    intro y inside
    have mem := List.of_mem_zip inside
    simp only [Full.Value.every,Bool.and_eq_true,List.all_map,List.all_eq_true] at ok
    exact ok.2 _ mem.2
  · cases made
    simpa [Pieces] using ok

theorem picked (ok : x.every label = true) (choice : pick ps x i = some (d,xs)) :
    Pieces xs := by
  induction ps generalizing i with
  | nil => contradiction
  | cons q rest ih =>
    rw [pick] at choice
    split at choice
    · obtain ⟨_,partsOk,eq⟩ := Option.map_eq_some_iff.mp choice
      cases eq
      exact pieces ok partsOk
    exact ih choice

theorem bound (ok : Valid s) (good : Pieces xs) (hit : bindAll s xs = some t) :
    Valid t := by
  induction xs generalizing s with
  | nil => cases hit;exact ok
  | cons y ys ih =>
    have tail : Pieces ys := fun z mem => good z (List.mem_cons_of_mem y mem)
    obtain ⟨slot,val⟩ := y
    cases slot with
    | none => exact ih ok tail hit
    | some j =>
      obtain ⟨_,write,last⟩ := Option.bind_eq_some_iff.mp hit
      exact ih (assignEvery ok (good (some j,val) (by simp)) write) tail last

theorem switched {out : Full.Change} (ok : Valid s) (got : Full.select s o ps = .ok out) :
    Valid out.data := by
  simp only [Full.select,bindOk,mustOk,pureOk,Prod.exists] at got
  obtain ⟨_,v,read,_,ys,choice,_,hit,eq⟩ := got
  obtain ⟨good,valid⟩ := operand ok read
  cases eq
  exact bound (s := {v with retired := lost ys ++ v.retired}) valid (picked good choice) hit

theorem branched {out : Full.Change} (ok : Valid s) (got : Full.branch s o = .ok out) :
    Valid out.data := by
  simp only [Full.branch,bindOk,mustOk,Prod.exists] at got
  obtain ⟨_,_,read,got⟩ := got
  split at got <;> try contradiction
  rename_i eq
  cases eq
  cases got
  exact (operand ok read).2

#print axioms operand
#print axioms switched
#print axioms branched
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Storage
