import HostHeapDepthCall

/-! When the program has no byte reader, changing the initial input stream
    preserves the stores of direct and recursive calls. Heap operations
    still pass their arguments through the original primitive. -/
namespace Makoto.S1.HostReserve.VC.Bounded
open Schema Raw Full
open Depth (Tracks)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def closed (p : Schema.Program) := p.fns.all fun g => !Calls.byteDecl g

def replace (input : Calls.Oracle) (s : Calls.State) : Calls.State := {s with input := input}
def changed (input : Calls.Oracle) (d : Calls.Change) : Calls.Change :=
  {d with data := replace input d.data}

variable {p : Schema.Program} {s : Calls.State} {dst : Option Nat} {i : Nat}
  {args : List Schema.Arg} {ghosts : List Schema.Spec} {r : Calls.Oracle}

theorem call : Tracks (changed r) (Calls.call p s dst i args ghosts)
    (Calls.call p (replace r s) dst i args ghosts) := by
  unfold Calls.call
  apply Tracks.bind; intro g
  apply Tracks.bind; intro
  apply Tracks.bind; rintro ⟨vs,looks,back,t⟩
  apply Tracks.bind; intro
  apply Tracks.bind; intro
  exact .inr rfl

theorem answer {t : Store} {v : Full.Value} :
    Tracks (changed r) (Calls.answer p s t v) (Calls.answer p (replace r s) t v) := by
  unfold Calls.answer
  simp only [replace]
  cases s.saved with
  | nil => exact .inr rfl
  | cons up rest =>
    apply Tracks.bind; intro
    apply Tracks.bind; rintro ⟨_,_⟩
    apply Tracks.bind; intro
    apply Tracks.bind; intro
    exact .inr rfl

theorem serve {g : Func} {op : HeapOp} :
    Tracks (changed r) (Calls.serve p s op g dst i args ghosts)
      (Calls.serve p (replace r s) op g dst i args ghosts) := by
  unfold Calls.serve
  apply Tracks.bind; intro
  apply Tracks.bind; rintro ⟨vs,looks,back,t⟩
  apply Tracks.bind; intro
  apply Tracks.bind; rintro ⟨ws,dead,v⟩
  apply Tracks.bind; intro
  apply Tracks.thenDo (up := changed r)
  · apply answer
  intro d
  exact .inr rfl

theorem reach (ok : closed p = true) :
    Tracks (changed r) (Calls.reach p s dst i args ghosts)
      (Calls.reach p (replace r s) dst i args ghosts) := by
  unfold Calls.reach
  cases idx : p.fns[i]? with
  | none => exact .inr rfl
  | some g =>
    have no := List.all_eq_true.mp ok g (List.mem_of_getElem? idx)
    have shut : Calls.readTarget g dst args ghosts = false := by
      simp at no
      simp [Calls.readTarget,no]
    simp only [must,bind,Except.bind,shut,Bool.false_eq_true,ite_false]
    cases Calls.opOf g with
    | some => exact serve
    | none =>
      cases Calls.output g dst args ghosts with
      | none => exact call
      | some out =>
        unfold Calls.emit
        simp only [replace]
        split <;> exact .inr rfl

theorem perform {op : StmtKind} (ok : closed p = true) :
    Tracks (changed r) (Calls.perform p s op) (Calls.perform p (replace r s) op) := by
  unfold Calls.perform
  apply Tracks.bind; intro
  apply Tracks.bind; intro
  split
  · exact reach ok
  · rename_i arg
    cases arg with
    | none => exact answer
    | some => apply Tracks.bind; rintro ⟨_,_⟩; exact answer
  · apply Tracks.bind; intro
    exact .inr rfl

theorem branch {o : Schema.Operand} :
    Tracks (changed r) (Calls.branch s o) (Calls.branch (replace r s) o) := by
  unfold Calls.branch
  apply Tracks.bind; intro
  apply Tracks.bind; intro
  exact .inr rfl

#print axioms call
#print axioms answer
#print axioms serve
#print axioms reach
#print axioms perform
#print axioms branch

end Makoto.S1.HostReserve.VC.Bounded
