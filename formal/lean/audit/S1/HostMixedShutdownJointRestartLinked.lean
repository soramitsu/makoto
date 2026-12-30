import HostMixedShutdownJointRestartParentAction

/-! After a host answer, relate the workers to a genuine replay
    prefix. Only the listener cursor can differ. The reply is kept
    in the listener's checked store. Cooperative metadata is used
    here solely to witness an invariant of the abstract task pool. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {level minimum slice : Nat}
    {worker caller : Raw.Budget} {o : Heap.Oracle} {m : Mutex.Machine}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
variable {j u : Signal.Joint} {n added : Nat} {xs : List Nat} {ks : List Turn}

namespace Interrupt.Restart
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

variable {f : Func} {body : Raw.Block} {sp : Shutdown.Spans} {fd : Int}
    {cap total phase : Nat} {a d g : Signal.Joint}
open Drain (Watch Settled)
open PoolCounter (Valid)

def Original (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (v : Mutex.Start) (d : Signal.Joint) :=
  ∃ ks n, replay p level minimum slice worker m (Signal.fresh v) ks = some (d,n)

structure Linked (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (v : Mutex.Start) (j : Signal.Joint) : Prop where
  id : j.main.id = 1
  active : Cooperative.Active j.main
  paid : ∃ xs, Signal.Paid p worker j.pool xs
  replay : ∃ d, Original p level minimum slice worker m v d ∧ Match j d ∧
    (j = d ∨ Settled p j)

theorem initial (v : Mutex.Start) :
    Linked p level minimum slice worker m v (Signal.fresh v) :=
  ⟨rfl,⟨rfl,rfl,rfl⟩,⟨[],Signal.initial p worker v⟩,_,⟨[],0,rfl⟩,
    .refl _,.inl rfl⟩

theorem Original.extend (h : Original p level minimum slice worker m v j)
    (go : Signal.step p worker (clock level minimum slice j) m j k = some u) :
    Original p level minimum slice worker m v u := by
  obtain ⟨ks,n,path⟩ := h
  have hit : step p level minimum slice worker m j 0 k = some u := by
    rw [step,ordinary go]
    exact go
  have next : replay p level minimum slice worker m j [(0,k)] =
      some (u,increments m j (route j 0 k)+0) := by
    simp only [replay,hit,Option.bind_eq_bind,Option.bind_some]
    rfl
  exact ⟨_,_,replayJoined path next⟩

theorem Original.meters (h : Original p level minimum slice worker m v j)
    (origin : Signal.Origins p worker m) (law : Duration.ListenerRules p worker m) :
    ∃ xs, Signal.Paid p worker j.pool xs := by
  obtain ⟨ks,n,path⟩ := h
  exact ⟨_,((recorded origin path).paid law (Signal.initial p worker v)).1⟩

theorem Linked.restart (link : Linked p level minimum slice worker m v j)
    (first : Reached p level minimum slice worker m v)
    (live : j.pool.tasks.read 1 = some (.live 10 w)) (pc : Again.atPC w = 72)
    (wide : 4 ≤ slice) (reply : Reply x) :
    ∃ r, Listener.Positive.awake p (time level minimum slice w) w x = some r ∧
      Linked p level minimum slice worker m v (withParent j r) := by
  obtain ⟨d,⟨ks,n,run⟩,related,current⟩ := link.replay
  have settled : Settled p j := current.elim
    (fun same => by subst d; exact first ks j n run w live pc) (fun ok => ok)
  obtain ⟨r,awake,_,kept⟩ := Restart.restart settled wide live pc reply level minimum
  obtain ⟨_,_,_,_,_,_,_,_,_,running,_⟩ := settled
  obtain ⟨_,paid⟩ := link.paid
  exact ⟨r,awake,link.id,link.active,⟨_,Signal.primary m paid live r⟩,
    d,⟨ks,n,run⟩,related.replace r,.inr (kept j.main running)⟩

#print axioms initial
#print axioms Original.extend
#print axioms Original.meters
#print axioms Linked.restart
end Interrupt.Restart
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
