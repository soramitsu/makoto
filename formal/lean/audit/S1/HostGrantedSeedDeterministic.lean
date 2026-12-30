import HostGrantedPreserveTransport

/-! Before any fork or host choice, one runnable parent can only
    resume or install a new cell. Check each concrete dispatch once,
    including the allocation index on every wrapper access, and
    transfer its unique outcome to all two-grant oracles. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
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

def forced (p : Schema.Program) (b : Raw.Budget) (rest : Mutex.Machine) (r : Mutex.Table) := do
  let some (.live 10 q) := r.tasks.read 1 | none
  guard (localRead p b q)
  match (Constructor.machine p b grant rest).dispatch q with
  | .next w => return r.resume 1 10 w
  | .newCell c k => return {r.resume 1 10 (k r.cells.next) with cells := r.cells.push c}
  | _ => none

def Sole (m : Mutex.Machine) (r t : Mutex.Table) :=
  execute m (.running r) [(1,false)] = some (.running t) ∧
    (∀ x, Tasks.Step m (.running r) x → x = .running t) ∧
    (∃ v, Only t v) ∧ t.tasks.next = r.tasks.next

theorem deterministic (both : Both o) (one : Only r q)
    (step : forced p b rest r = some t) :
    Sole (Constructor.machine p b o rest) r t := by
  simp only [forced,one.1,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at step
  obtain ⟨_,early,step⟩ := step
  have hit := dispatch (rest := rest) both early
  split at step
  · rename_i w next
    cases step
    have caseAction := hit.trans next
    refine ⟨?_,?_,⟨_,one.resume w⟩,rfl⟩
    · simp only [execute,List.map_cons,Tasks.Selection.Terminal.play,
        Tasks.Selection.Terminal.runOne,Coverage.decision,one.1,caseAction]
      rfl
    intro x go
    have run := one.schedule.mp go
    rw [caseAction] at run
    cases run
    rfl
  · rename_i c k next
    cases step
    have caseAction := hit.trans next
    refine ⟨?_,?_,⟨_,one.resume (k r.cells.next)⟩,rfl⟩
    · simp only [execute,List.map_cons,Tasks.Selection.Terminal.play,
        Tasks.Selection.Terminal.runOne,Coverage.decision,one.1,caseAction]
      rfl
    intro x go
    have run := one.schedule.mp go
    rw [caseAction] at run
    cases run
    rfl
  contradiction

def seed (p : Schema.Program) (b : Raw.Budget) (rest : Mutex.Machine) :
    Nat → Mutex.Table → SharedHeap.State → Option (Mutex.Table × List Sweep.Change)
  | 0,r,_ => some (r,[])
  | n+1,r,s => do
    guard (Payload.Inventory.balanced policy.view policy.read r s.refs)
    let t ← forced p b rest r
    let z ← Grant.paid s (policy.changes r t)
    let (u,k) ← seed p b rest n t z
    return (u,policy.changes r t ++ k)

inductive Segment (m : Mutex.Machine) (o : Heap.Oracle) :
    Nat → Mutex.Table → SharedHeap.State → Mutex.Table → Prop
  | done {r : Mutex.Table} {s : SharedHeap.State} : Segment m o 0 r s r
  | move {n : Nat} {r t u : Mutex.Table} {s z : SharedHeap.State}
      (held : Payload.Inventory.balanced policy.view policy.read r s.refs = true)
      (step : Sole m r t)
      (effect : Sweep.applyAll o s (policy.changes r t) = some z)
      (suffix : Segment m o n t z u) : Segment m o (n+1) r s u

theorem forcedSteps (both : Both o) (one : Only r q)
    (trace : seed p b rest n r s = some (t,cs)) :
    let m := Constructor.machine p b o rest
    preload m r (List.replicate n (1,false)) = some (t,cs) ∧
      Segment m o n r s t ∧ t.tasks.next = r.tasks.next ∧ ∃ v, Only t v := by
  induction n generalizing r s q cs with
  | zero => cases trace; exact ⟨rfl,.done,rfl,_,one⟩
  | succ n ih =>
    simp only [seed,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq,Static.guarded] at trace
    obtain ⟨_,held,_,go,_,paid,_,_,more,rfl,rfl⟩ := trace
    have singleStep := deterministic both one go
    obtain ⟨_,sole⟩ := singleStep.2.2.1
    obtain ⟨step,tail,size,last⟩ := ih sole more
    refine ⟨?_,.move held singleStep (applyPaid both paid) tail,size.trans singleStep.2.2.2,last⟩
    simp only [List.replicate_succ,preload,singleStep.1,Option.bind_eq_bind,Option.bind_some,step]
    rfl

#print axioms deterministic
#print axioms forcedSteps
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
