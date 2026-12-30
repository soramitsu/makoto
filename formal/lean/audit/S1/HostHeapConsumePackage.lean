import HostHeapConsumeEntry

/-! A checked package may expose producers as well as consumers.
    Every body must belong to one of these two verified classes and
    every bodyless declaration must be a matching Shared operation.
    Extraneous declarations with unsupported rules fail the check. -/
namespace Makoto.S1.HostReserve.Shared.Consume
open Schema Raw Full Raw.Full.SharedHeap
open Alias (blank)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def accepts (p : Schema.Program) (a : Interface) :=
  p.specFns.isEmpty && p.lemmas.isEmpty && p.examples.isEmpty &&
  (p.fns.any fun f => (check p a f).isSome) &&
  p.fns.zipIdx.all fun (g,i) =>
    if g.body.isSome then (check p a g).isSome || (Export.check p g a).isSome else
      (decide (Calls.opOf g = some .SharedTryNew) && linkedOp p a i .SharedTryNew) ||
      (decide (Calls.opOf g = some .SharedClone) && linkedOp p a i .SharedClone)

def verify (bs : List UInt8) (a : Interface) : Option Schema.Program := do
  let p ← decodeAll bs
  guard (accepts p a)
  return p

variable {bs : List UInt8} {p : Schema.Program} {a : Interface} {f : Func}
    {q : VC.Input} {j : Job} {o : Heap.Oracle}

theorem verified (ok : verify bs a = some p) : decodeAll bs = some p ∧ accepts p a = true := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨p,read,_,pass,rfl⟩ := ok
  exact ⟨read,pass⟩

theorem fromBytes (ok : verify bs a = some p) :
    (∀ v, Raw.Represents bs v ↔ v = p) ∧
    ∀ i g body, p.fns[i]? = some g → g.body = some body →
      (∃ task, check p a g = some task ∧
        ∀ request : VC.Input, request.fid = i → Static.Admissible p g request.args →
          ∀ oracle, Safe bs p g a task request oracle) ∨
      (∃ label n, Export.check p g a = some (label,n) ∧
        ∀ request : VC.Input, request.fid = i → Static.Admissible p g request.args →
          ∀ oracle, Export.Safe bs p g a request oracle body label n) := by
  obtain ⟨read,pass⟩ := verified ok
  refine ⟨Raw.uniqueAt read,?_⟩
  intro i g body atFn actual
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).2 (g,i)
    (List.mk_mem_zipIdx_iff_getElem?.mpr atFn)
  simp only [actual,Option.isSome_some,if_true,Bool.or_eq_true,
    Option.isSome_iff_exists,Prod.exists] at row
  rcases row with ⟨task,test⟩|⟨label,n,test⟩
  · exact .inl ⟨task,test,fun request same good => sound read (same.symm ▸ atFn) test good⟩
  exact .inr ⟨label,n,test,fun request same good =>
    Export.sound read (same.symm ▸ atFn) actual test good⟩

theorem success (ok : verify bs a = some p) (idx : p.fns[q.fid]? = some f)
    (test : check p a f = some j) (good : Static.Admissible p f q.args)
    (depth : 2 ≤ q.budget.depth) (time : ticks j o q.next ≤ q.budget.steps)
    (room : ticks j o q.next+1 ≤ q.fuel) :
    ∃ out, entry bs a q o = .success out ∧ Done p f a j q o out := by
  have ran := sound (verified ok).1 idx test good o
  unfold Safe at ran
  cases done : entry bs a q o with
  | rejected why site tick =>
    rw [done] at ran
    rcases ran.2 with h|h|h <;> omega
  | success out =>
    rw [done] at ran
    exact ⟨out,rfl,ran⟩

#print axioms fromBytes
#print axioms success
end Makoto.S1.HostReserve.Shared.Consume
