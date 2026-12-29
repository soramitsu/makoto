import HostTaskRoundDirectFault

/-! When the entry has no return clauses, only the actual
    dispatch faults remain after initialization. Resolve refusal,
    deadlock, returns and callback failure via the operational rules. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Tasks.Selection (fork readCell readCell_iff)
open Cycle (Stamp)
variable {m : Mutex.Machine} {r t u : Mutex.Table} {yes charge : Bool}
    {q w : Mutex.Start} {s : Stamp} {misses : Nat}

open EchoLock (stats statsValue)
open EchoLock.Record (Word word recValue top)
open Mutex.Accept
variable {a : HostBox.Request emptyObs} {o : Heap.Oracle} {act : Mutex.Act}
    {worker : Raw.Budget} {id tag : Nat} {rx tx x y : Int} {d : Continuous.Lock}
    {call : Tasks.Lock Mutex.Start Raw.Full.Value Raw.Full.Fault}

variable [Meaning] {c : Raw.Config Raw.Window} {st : Store}

theorem ordinaryOrJobs (opening : Opening p a q f c st)
    (fid : a.fid = 10) (empty : f.ensures = [])
    (setup : install p a worker q = some r)
    (aligned : Aligned (scheduled p a worker) r)
    (clear : ∀ why, ¬ Reported (scheduled p a worker) r why)
    {state : Phase emptyObs}
    (path : Reach p f a (workerTail p a worker) (origin a f c st) state) :
    Entry.Post p f a (workerTail p a worker) state := by
  have good := opening.trail path
  cases state with
  | refused => exact False.elim good
  | core n z u =>
    refine ⟨by simp,by simp,⟨?_,?_⟩,by simp⟩
    · intro stuck
      cases n with
      | zero => exact False.elim (stuck _ .spent)
      | succ => exact False.elim (stuck _ .core)
    · rintro ⟨_,bad⟩
      cases bad
  | jobs out =>
    change Tasks.Reachable (scheduled p a worker) (Tasks.initial a.fid q) out at good
    rw [fid] at good
    cases out with
    | fault why => exact False.elim (clear why ((handoffFault setup aligned).mp good))
    | running t =>
      obtain ⟨out,step⟩ := handoffEnabled setup aligned good
      refine ⟨by simp,by simp,⟨?_,?_⟩,by simp⟩
      · intro stuck
        exact False.elim (stuck _ (.jobs step))
      · rintro ⟨_,bad⟩
        cases bad
    | exit v =>
      refine ⟨by simp,by simp,⟨fun _ => ⟨v,rfl⟩,?_⟩,?_⟩
      · rintro _ _ move
        cases move with
        | jobs step => cases step
      · simp [Promises,Raw.Full.Goal.Post,empty]

theorem service_iff (opening : Opening p a q f c st)
    (fid : a.fid = 10) (empty : f.ensures = [])
    (setup : install p a worker q = some r)
    (aligned : Aligned (scheduled p a worker) r) :
    Service.Correct p a f (workerTail p a worker) (.handoff q) ↔
      ∀ why, ¬ Reported (scheduled p a worker) r why := by
  constructor
  · rintro ⟨_,_,opened,_,_,valid⟩ why fault
    have path := (handoffFault setup aligned).mpr fault
    rw [← fid] at path
    exact (valid _ (opened.runs path)).2.1 why rfl
  · intro clear
    exact ⟨c,st,opening,opening.owners,opening.issued.2.1,fun _ path =>
      ordinaryOrJobs opening fid empty setup aligned clear path⟩


#print axioms ordinaryOrJobs
#print axioms service_iff
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
