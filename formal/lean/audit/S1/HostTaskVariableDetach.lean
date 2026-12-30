import HostTaskVariableInstall
import HostCellReturnFrame

/-! Consume the result supplied to the spawn continuation. The slot
    determines which path to check. Only the scheduler supplies a
    successful task id. No count is inferred from elapsed time. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Mutex (Start generic)
open Mutex.Accept
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
variable {q u c : Start} {xs : List Nat} {x : Int} {again : Bool}
    {m : Mutex.Machine} {o : Heap.Oracle}

open Worker.Joint.Single (cells)
variable {j : Post.Task} {s : HostSpawn.Snapshot}

def optionAt (q : Start) : Option Post.Task :=
  match q.aux 35 with
  | some (.optional none) => some none
  | some (.optional (some (.task i))) => some (some i)
  | _ => none

def frame (q : Start) : HostSpawn.Snapshot := ⟨q.aux,Post.source.grants⟩

theorem optionBack (q : Start) (j : Post.Task) :
    optionAt (Mutex.Accept.back q j) = some j := by
  cases j <;> rfl

theorem prior (q : Start) (j : Post.Task) :
    let a := cells.args 1 0
    Post.working (Mutex.Accept.back q j) j =
      HostSpawn.reply (frame q) (EchoSpawn.request (frame q) a) j := rfl

theorem consumed (checked : EchoDetach.check p = true) (available : EchoDetach.Free (frame q))
    (j : Post.Task) :
    let old := Post.working (Mutex.Accept.back q j) j
    let out := if j.isSome then frame q else EchoDetach.failure (frame q)
    EchoDetach.run p old = some (j,out) ∧
    (∀ i tag, HostSpawn.permits old (.worker i tag) ↔ j = some i ∧ tag = 14) ∧
    (∀ i tag, ¬HostSpawn.permits out (.worker i tag)) := by
  intro old out
  have free : ∀ i, EchoDetach.FreshId (frame q) i := by
    intro i tag h
    rcases h with ⟨_,_,eq⟩|⟨_,mem,_⟩
    · cases eq
    · cases mem
  refine ⟨EchoDetach.routed checked available (cells.args 1 0) j (fun i _ => free i),?_,?_⟩
  · intro i tag
    constructor
    · intro h
      rcases h with ⟨_,_,eq⟩ | ⟨⟨w,t⟩,mem,eq⟩
      · cases eq
      cases j <;> simp [old,Post.working,SharedCells.resume,Post.source] at mem
      simp_all
    rintro ⟨rfl,rfl⟩
    exact .inr ⟨(i,14),by simp [old,Post.working,SharedCells.resume],rfl⟩
  · intro i tag
    unfold out
    split <;> exact free i tag


#print axioms optionBack
#print axioms prior
#print axioms consumed
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
