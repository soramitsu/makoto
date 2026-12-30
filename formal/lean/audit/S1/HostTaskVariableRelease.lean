import HostTaskVariableSchedule

/-! Bind a scheduled run to the decoded entry and the recorded caller.
    Successful terminal checks exhibit an actual reachable return.
    Neither a bounded wait nor a failed selection establishes one. -/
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

open Mutex.Accept.Continuous.Duration
open Rounds (Log freshPool)
variable {r : Mutex.Table} {ds : List (Nat × Bool)} {a : HostBox.Request emptyObs}
    {minimum slice : Nat} {worker : Raw.Budget}

def activeAt (p : Schema.Program) (a : HostBox.Request emptyObs)
    (minimum slice : Nat) (worker : Raw.Budget) :=
  combined p a a.budget.depth minimum slice worker a.budget.steps a.oracle

def replay (bs : List UInt8) (a : HostBox.Request emptyObs)
    (minimum slice : Nat) (worker : Raw.Budget) (ds : List (Nat × Bool)) :
    Option (Schema.Program × Start × Mutex.Table) := do
  let p ← EchoLock.decode bs
  guard (a.fid == 10 && Mutex.Accept.Continuous.Duration.layout p && clearEntry p)
  let .handoff q := Constructor.Entry.Dispatch.start p a | none
  let r ← turns (activeAt p a minimum slice worker) ds (freshPool q)
  return (p,q,r)

theorem replayed (hit : replay bs a minimum slice worker ds = some (p,q,r)) :
    let driver := activeAt p a minimum slice worker
    Raw.decodeAll bs = some p ∧ a.fid = 10 ∧ Constructor.Entry.Dispatch.start p a = .handoff q ∧
    Tasks.Reachable driver (Tasks.initial 10 q) (.running r) ∧
    ds.length ≤ (ds.map Prod.fst).count 1 * (worker.steps+1) ∧
    ∃ es, Log driver (freshPool q) es r ∧ es.map Prod.fst = ds.map Prod.fst := by
  simp only [replay,EchoLock.decodeExact,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Bool.and_eq_true,beq_iff_eq] at hit
  obtain ⟨v,dec,_,⟨⟨fid,code⟩,entry⟩,hit⟩ := hit
  split at hit <;> try contradiction
  rename_i w arrived
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
  obtain ⟨_,run,rfl,rfl,rfl⟩ := hit
  have rules : ListenerRules v worker (activeAt v a minimum slice worker) := combinedRules code entry
  obtain ⟨es,path,same,cost⟩ := measured rules run
  exact ⟨dec,fid,arrived,path.reachable,cost,es,path,same⟩

def returnedZero (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine) (u : Start) : Bool :=
  match Positive.finish p b u,m.dispatch u with
  | some (.ret x),.ret y => x == y
  | _,_ => false

theorem exit (hit : replay bs a minimum slice worker ds = some (p,q,r))
    (live : r.tasks.read 1 = some (.live 10 u))
    (zero : returnedZero p b (activeAt p a minimum slice worker) u = true) :
    Tasks.Reachable (activeAt p a minimum slice worker) (Tasks.initial 10 q)
      (.exit (number 0 .U8)) := by
  apply Tasks.Reachable.step (replayed hit).2.2.2.1
  apply Tasks.Step.schedule live
  unfold returnedZero at zero
  split at zero <;> try contradiction
  rename_i x y finish ret
  rw [ret,← beq_iff_eq.mp zero]
  exact (Positive.terminal finish _ _ _).mpr rfl


#print axioms replayed
#print axioms exit
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
