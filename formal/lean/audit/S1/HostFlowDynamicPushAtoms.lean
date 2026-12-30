import HostHeapBoundedContract
import HostHeapBoundedInputs
import HeapRecords

/-! Read a sequence literal from the checked postcondition. Element
    positions refer to the incoming parameters, in source order. -/
namespace Makoto.S1.HostReserve.VC.PushAudit
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def item (f : Func) (args : List Full.Value) (t : Schema.Ty) : Schema.Spec → Option Full.Value
  | ⟨.Local i,u,_⟩ => do
    let d ← f.locals[i]?
    guard (i < f.params.length ∧ u = t ∧ d.ty = t)
    args[i]?
  | ⟨.Bool b,.Bool,_⟩ => do
    guard (t = .Bool)
    return bit b
  | ⟨.Int text,.Int k,_⟩ => do
    let n ← text.toInt?
    guard (t = .Int k ∧ Data.inRange k n = true)
    return number n k
  | _ => none

def sequence (f : Func) (args : List Full.Value) (t : Schema.Ty) :
    Schema.Spec → Option (List Full.Value)
  | ⟨.SeqEmpty,.Seq u,_⟩ => do
    guard (u = t)
    return []
  | ⟨.SeqLit terms,.Seq u,_⟩ => do
    guard (u = t)
    terms.mapM (item f args t)
  | _ => none

variable [Meaning] {p : Schema.Program} {f : Func} {args : List Full.Value}
    {t : Schema.Ty} {x : Full.Value} {xs : List Full.Value} {s : Schema.Spec}
    {terms : List Schema.Spec}

def original (args : List Full.Value) (v : Full.Value) : Goal.View :=
  ⟨Goal.inputs args,Goal.inputs args,image v,fun _ => .unit⟩

theorem value (v : Full.Value) (ok : item f args t s = some x) :
    mean p (original args v) s = image x := by
  unfold item at ok
  split at ok <;> try contradiction
  all_goals simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  · obtain ⟨_,_,_,_,hit⟩ := ok
    simp only [mean,original,Goal.inputs,hit,Option.map_some,Option.getD_some]
  · obtain ⟨_,_,rfl⟩ := ok
    simp [mean,image,bit,Goal.label,Image.bool]
  · obtain ⟨_,read,_,_,rfl⟩ := ok
    simp [mean,read,image,number,Goal.label,Image.int]

theorem values (v : Full.Value) (ok : terms.mapM (item f args t) = some xs) :
    means p (original args v) terms = xs.map image := by
  induction terms generalizing xs with
  | nil => cases ok; simp [means]
  | cons a as ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,hit,_,rest,rfl⟩ := ok
    rw [means,value v hit,ih rest,List.map_cons]

theorem ordered (v : Full.Value) (ok : sequence f args t s = some xs) :
    mean p (original args v) s = .node .list (xs.map image) := by
  unfold sequence at ok
  split at ok <;> try contradiction
  all_goals simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  · obtain ⟨_,_,eq⟩ := ok
    cases eq
    simp [mean]
  obtain ⟨_,_,got⟩ := ok
  rw [mean,values v got]

#print axioms ordered
end Makoto.S1.HostReserve.VC.PushAudit
