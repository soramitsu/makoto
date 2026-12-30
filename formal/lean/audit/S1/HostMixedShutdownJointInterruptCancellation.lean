import HostMixedShutdownJointInterruptReplay

/-! External cancellation is not an invented scheduler turn. When
    cancellation races an actual worker at a blocked listener, the
    first wake supplies the reply. The resumed source slot receives
    that value once and retries under the listener's own clock. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {level minimum slice : Nat}
    {worker caller : Raw.Budget} {o : Heap.Oracle} {m : Mutex.Machine}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
variable {j u : Signal.Joint} {n added : Nat} {xs : List Nat} {ks : List Turn}

namespace Interrupt
open Offset.Alone (Safe)
variable {i tag : Nat} {yes : Bool} {v : Mutex.Start}
    {b : Raw.Budget} {s t : Mutex.Table} {z : PoolState emptyObs}

open HostReserve.VC (actual)
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
variable {req service : HostBox.Request emptyObs} {bs observer bytes : List UInt8}
    {doc : Document} {packet : Packet} {ls : List Ukehi.Line} {profile : String}
    {rows : List (List UInt8)} {pick : Profiles.Policy} {extra : Nat} {prior : Drivers}

open Listener.Positive (codes)
open Listener.Configured (time)
variable {x : Raw.Full.Value} {w r : Mutex.Start} {k : Signal.Choice} {now : Nat}

variable {K : Signal.Joint → Prop}

def cancelled (j : Signal.Joint) : Signal.Joint :=
  {j with main := Cooperative.cancel codes j.main}

def Delivered (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (j : Signal.Joint) (x : Raw.Full.Value) :=
  let b := clock level minimum slice j
  ∃ u v w, Signal.resume p b j = some u ∧
    j.pool.tasks.read 1 = some (.live 10 v) ∧
    u.pool.tasks.read 1 = some (.live 10 w) ∧
    Listener.Positive.Retried p b v x w ∧ u.main.wake = none ∧
    Signal.resume p b u = none ∧
    Tasks.Step (driver p level minimum slice worker m) (.running j.pool) (.running u.pool)

theorem deliver (cover : Covers p (time level minimum slice v) v)
    (live : j.pool.tasks.read 1 = some (.live 10 v)) (reply : Reply x)
    (id : j.main.id = 1) (on : j.main.wait = .ready)
    (empty : j.main.result = none) (got : j.main.wake = some x) :
    Delivered p level minimum slice worker m j x := by
  have prep : Prepared p level minimum slice j := by
    intro w slot _
    cases slot.symm.trans live
    exact cover
  obtain ⟨w,awake⟩ := cover x reply
  let u : Signal.Joint := ⟨j.pool.resume 1 10 w,{j.main with wake := none}⟩
  have returned : Signal.resume p (clock level minimum slice j) j = some u := by
    simp [Signal.resume,clock,live,Listener.Positive.wake,on,id,empty,got,awake,guard,u]
  obtain ⟨q,r,y,slot,seen,back,pool,state,once⟩ := Signal.resumed returned
  cases slot.symm.trans live
  cases seen.symm.trans got
  exact ⟨u,v,r,returned,live,by simp [pool,Tasks.Pool.resume,Tasks.Table.put],back,
    rfl,once,awakened prep returned⟩

theorem shifted (wait : j.main.wait = .park none)
    (hit : Signal.notify p worker m j i = some u) :
    Signal.notify p worker m (cancelled j) i =
      some ⟨u.pool,Cooperative.unpark codes (cancelled j).main⟩ := by
  have notice := Signal.signalled hit
  have id : (cancelled j).main.id = 1 := by
    simp [cancelled,Cooperative.cancel,wait,Cooperative.Meta.woken,notice.target]
  obtain ⟨q,_,_,_,live,_⟩ := notice.issued
  simp only [Signal.notify,live,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    bne_iff_ne] at hit
  obtain ⟨_,_,hit⟩ := hit
  split at hit <;> try contradiction
  rename_i bad
  obtain ⟨⟨c,a,state⟩,sent,last⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,retired,_⟩ := Option.bind_eq_some_iff.mp last
  simp only [Signal.send,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at sent
  obtain ⟨_,_,_,_,run,rfl,rfl,_⟩ := sent
  have same : (cancelled j).pool = j.pool := rfl
  simp [Signal.notify,notice.worker,same,live,bad,Signal.send,id,run,retired,notice.after,guard]

#print axioms deliver
#print axioms shifted
end Interrupt
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
