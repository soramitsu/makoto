import HostTypedRefusalCapture

/-! Recover captures for the original socket path, the retry path
    and the listener with an independent worker budget. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex (Start)
open Mutex.Accept.WorkerTurn (Config Mem)
namespace RefusalFrames

variable {p : Schema.Program} {worker caller : Raw.Budget} {b : Raw.Budget} {q v w u z : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}
variable {act : Mutex.Act} {xs : List Nat} {c : Config} {a : HostBox.Request emptyObs}


def Issued (p : Schema.Program) (q : Start) : Mutex.Act → Prop
  | .spawn tag child k => tag = 14 ∧ ∃ x y, Capture p q child k x y
  | _ => True

theorem ordinary (seen : Visits p b q EchoShared.launch u)
    (clear : hole u 35 = true) (memory : u.data = q.data) (frame : u.aux = q.aux)
    (copies : ∃ src a w, parentSlots q = some src ∧ EchoSpawn.prepare p src 3 = some a ∧
      Relay.run p (EchoSpawn.request src a) 4 7 (Relay.echo pair a.socket a.limit)
        worker u = some (v,w)) :
    Issued p q (.spawn 14 v (Mutex.Accept.back u)) := by
  obtain ⟨src,d,w,hit,made,go⟩ := copies
  have args := prepared hit made
  obtain ⟨rfl,socket,index⟩ := unpack hit args
  obtain ⟨_,data,held,code⟩ := delivered go
  have free := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp clear).2
  rw [frame] at free
  refine ⟨rfl,d.socket,d.limit,args,socket,index,free,data,held,code,?_,b,q,u,seen,rfl,fun _ => rfl⟩
  intro j
  simp [Mutex.Accept.back,memory,frame]

theorem socket (ok : Relay.Entry.Socket.offer p o q = some (u,v)) :
    Issued p q (.spawn 14 v (Mutex.Accept.back u)) := by
  simp only [Relay.Entry.Socket.offer,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨x,_,_,_,_,d,made,_,_,sent,rfl,rfl⟩ := ok
  obtain ⟨received,data,held,code⟩ := delivered sent
  simp only [Mutex.Accept.prepare,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at made
  obtain ⟨f,_,_,_,_,path,src,hit,_,_,first,_,_,second,_,_,_,child,rfl,rfl⟩ := made
  rw [(HostSpawn.Decoded.prepared child).workerId] at code
  have args := request first second child received
  obtain ⟨rfl,socket,index⟩ := unpack hit args
  simp only [checkPath,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at path
  obtain ⟨_,route,_,_,_,clear,rfl⟩ := path
  obtain ⟨seen,memory,frame⟩ := visited route
  have free := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp clear).2
  rw [frame] at free
  refine ⟨rfl,x,0,args,socket,index,free,data,held,code,?_,_,q,_,seen,rfl,fun _ => rfl⟩
  intro j
  simp [Mutex.Accept.back,memory,frame]

theorem parent : Issued p q (Relay.Entry.Socket.action p o worker q) := by
  unfold Relay.Entry.Socket.action
  split
  · split
    · split <;> trivial
    unfold Continuous.Rounds.action
    split
    · unfold Continuous.dispatch
      split <;> trivial
    · split <;> trivial
    · split <;> trivial
    trivial
  split
  · trivial
  split
  · split <;> trivial
  unfold Mutex.Accept.dispatch
  split
  · exact socket (by assumption)
  trivial

theorem retry (ok : Again.attempt p b q = some act) : Issued p q act := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
    obtain ⟨j,_,_,ok⟩ := ok
    cases j <;> obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok <;> cases eq <;> trivial
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,rfl⟩ := ok
  trivial

theorem cycle : Issued p q ((Cycle.driver p o b worker).dispatch q) := by
  cases extra : Cycle.extra p b q with
  | some op =>
    rw [Cycle.taken extra]
    cases Cycle.turn extra with
    | offer h => exact ordinary h.seen h.clear h.unchanged.1 h.unchanged.2 h.copies
    | finish | granted | denied | counted => trivial
  | none =>
    rw [Cycle.still extra]
    by_cases stop : Relay.Entry.Socket.action p o worker q = .fault .limit
    · cases run : Again.attempt p b q with
      | some op => rw [Again.exactStep run stop]; exact retry run
      | none => rw [Again.retained run,stop];trivial
    rw [Again.same stop]
    exact parent

#print axioms ordinary
#print axioms socket
#print axioms parent
#print axioms retry
#print axioms cycle
end RefusalFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
