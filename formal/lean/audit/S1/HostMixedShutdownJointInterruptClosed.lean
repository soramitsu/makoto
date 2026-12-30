import HostMixedShutdownJointInterruptReplay

/-! A proof invariant for the abstract driver. Its ordinary and
    notification cases use real joint turns. At a park, both external
    replies must execute checked Core and reestablish the invariant
    on the resulting task pool. No task-safety premise is used. -/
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

structure Closed (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (K : Signal.Joint → Prop) : Prop where
  active : ∀ j, K j → Cooperative.Active j.main
  paid : ∀ j, K j → ∃ xs, Signal.Paid p worker j.pool xs
  ready : ∀ j, K j → Signal.Tree.Ready p worker (clock level minimum slice j) m j
  turn : ∀ j, K j → ∀ i yes u, Signal.turn p worker m j i yes = some u → K u
  post : ∀ j, K j → ∀ i u, Signal.notify p worker m j i = some u → K u
  restart : ∀ j, K j → ∀ v, j.pool.tasks.read 1 = some (.live 10 v) → Again.atPC v = 72 →
    ∀ x, Reply x → ∃ w state, Listener.Positive.awake p (time level minimum slice v) v x =
      some w ∧ K ⟨j.pool.resume 1 10 w,state⟩

def Result (K : Signal.Joint → Prop) (z : PoolState emptyObs) :=
  z = .exit (number 0 .U8) ∨ ∃ j, K j ∧ z = .running j.pool

def Handles (K : Signal.Joint → Prop) (m : Mutex.Machine) (s : Mutex.Table)
    (i tag : Nat) (v : Mutex.Start) :=
  (∃ z, Tasks.Fire m s i tag (m.dispatch v) z) ∧
    ∀ z, Tasks.Fire m s i tag (m.dispatch v) z → Result K z

theorem Closed.atReply (h : Closed p level minimum slice worker m K) (good : K j)
    (live : j.pool.tasks.read 1 = some (.live 10 v)) (pc : Again.atPC v = 72) :
    Handles K (driver p level minimum slice worker m) j.pool 1 10 v := by
  have restart := h.restart j good v live pc
  have cover : Covers p (time level minimum slice v) v := by
    intro x reply
    obtain ⟨w,_,hit,_⟩ := restart x reply
    exact ⟨w,hit⟩
  obtain ⟨w,hit⟩ := cover _ (.inl rfl)
  have actionAt : (driver p level minimum slice worker m).dispatch v =
      receive p (time level minimum slice v) v := by simp [driver,action,requested hit]
  unfold Handles
  rw [actionAt]
  refine ⟨⟨_,(fired cover).mpr ⟨_,_,.inl rfl,hit,rfl⟩⟩,?_⟩
  intro z fire
  obtain ⟨x,u,reply,run,rfl⟩ := (fired cover).mp fire
  obtain ⟨w,state,back,next⟩ := restart x reply
  cases run.symm.trans back
  exact .inr ⟨_,next,rfl⟩

theorem Closed.atPost (h : Closed p level minimum slice worker m K) (good : K j)
    (live : j.pool.tasks.read i = some (.live tag v))
    (hit : Signal.notify p worker m j i = some u) :
    Handles K (driver p level minimum slice worker m) j.pool i tag v := by
  obtain ⟨ret,rfl⟩ := notifyAction (level := level) (minimum := minimum)
    (slice := slice) hit live
  have notice := Signal.signalled hit
  unfold Handles
  rw [ret]
  refine ⟨⟨_,.finish notice.worker⟩,?_⟩
  intro z fire
  cases fire with
  | exit entry => exact (notice.worker entry).elim
  | finish =>
    exact .inr ⟨_,h.post j good i u hit,by rw [notice.after]; rfl⟩

#print axioms Closed.atReply
#print axioms Closed.atPost
end Interrupt
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
