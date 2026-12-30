import HostGrantedGeneralPaid

/-! Replay the six publication edges on the actual scheduler.
    This includes renewal turns, which may use a different grant
    source from the initial caller. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family.PublicationCheck
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}

open Coverage.Transcript.Startup
open Offset.Alone (Only)
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
variable {p : Schema.Program} {rest : Mutex.Machine} {n minimum slice : Nat}
    {pick : Profiles.Policy} {b : Raw.Budget} {s z : SharedHeap.State}
    {cs : List Sweep.Change} {v : Mutex.Start}

def forced (m : Mutex.Machine) (r : Mutex.Table) := do
  let some (.live 10 q) := r.tasks.read 1 | none
  match m.dispatch q with
  | .next w => return r.resume 1 10 w
  | .newCell c k => return {r.resume 1 10 (k r.cells.next) with cells := r.cells.push c}
  | _ => none

theorem deterministic (one : Only r q)
    (step : forced m r = some t) :
    Sole m r t := by
  simp only [forced,one.1] at step
  split at step
  · rename_i w next
    cases step
    refine ⟨?_,?_,⟨_,one.resume w⟩,rfl⟩
    · simp only [execute,List.map_cons,Tasks.Selection.Terminal.play,
        Tasks.Selection.Terminal.runOne,Coverage.decision,one.1,next]
      rfl
    intro x go
    have run := one.schedule.mp go
    rw [next] at run
    cases run
    rfl
  · rename_i c k next
    cases step
    refine ⟨?_,?_,⟨_,one.resume (k r.cells.next)⟩,rfl⟩
    · simp only [execute,List.map_cons,Tasks.Selection.Terminal.play,
        Tasks.Selection.Terminal.runOne,Coverage.decision,one.1,next]
      rfl
    intro x go
    have run := one.schedule.mp go
    rw [next] at run
    cases run
    rfl
  contradiction

def seed (m : Mutex.Machine) :
    Nat → Mutex.Table → SharedHeap.State → Option (Mutex.Table × List Sweep.Change)
  | 0,r,_ => some (r,[])
  | n+1,r,s => do
    guard (Payload.Inventory.balanced policy.view policy.read r s.refs)
    let t ← forced m r
    let z ← Grant.paid s (policy.changes r t)
    let (u,k) ← seed m n t z
    return (u,policy.changes r t ++ k)

theorem forcedSteps (both : Both o) (one : Only r q)
    (trace : seed m n r s = some (t,cs)) :
    preload m r (List.replicate n (1,false)) = some (t,cs) ∧
      Segment m o n r s t ∧ t.tasks.next = r.tasks.next ∧ ∃ v, Only t v := by
  induction n generalizing r s q cs with
  | zero => cases trace; exact ⟨rfl,.done,rfl,_,one⟩
  | succ n ih =>
    simp only [seed,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq,Static.guarded] at trace
    obtain ⟨_,held,_,go,_,paid,_,_,more,rfl,rfl⟩ := trace
    have singleStep := deterministic one go
    obtain ⟨_,sole⟩ := singleStep.2.2.1
    obtain ⟨step,tail,size,last⟩ := ih sole more
    refine ⟨?_,.move held singleStep (applyPaid both paid) tail,size.trans singleStep.2.2.2,last⟩
    simp only [List.replicate_succ,preload,singleStep.1,Option.bind_eq_bind,Option.bind_some,step]
    rfl

def check (m : Mutex.Machine) (q : Mutex.Start) := do
  let (t,cs) ← seed m 6 (Mutex.initial q) (fresh 0)
  guard (shape cs && scan t)
  return t

theorem checked (hit : check m q = some r) (both : Both o) :
    setup m q = some r ∧ Segment m o 6 (Mutex.initial q) (fresh 0) r := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Static.guarded,Bool.and_eq_true] at hit
  obtain ⟨r,_,run,_,⟨shape,valid⟩,rfl⟩ := hit
  obtain ⟨trace,series,size,_⟩ := forcedSteps both (show Only (Mutex.initial q) q from Offset.Alone.alone q) run
  refine ⟨?_,series⟩
  change r.tasks.next = 2 at size
  rw [setup,trace]
  simp [size,shape,valid,guard]

#print axioms checked
#print axioms deterministic
#print axioms forcedSteps
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family.PublicationCheck
