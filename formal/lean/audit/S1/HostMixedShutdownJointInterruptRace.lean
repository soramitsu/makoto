import HostMixedShutdownJointInterruptCancellation

/-! Compare the actual worker firing with cancellation before and
    after notification. The worker retires in the same task slot
    and the listener receives the winning reply in both orders. -/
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

theorem race (cover : Covers p (time level minimum slice v) v)
    (live : j.pool.tasks.read 1 = some (.live 10 v))
    (wait : j.main.wait = .park none) (empty : j.main.result = none)
    (hit : Signal.notify p worker m j i = some u) :
    let early : Signal.Joint := ⟨u.pool,Cooperative.unpark codes (cancelled j).main⟩
    Signal.notify p worker m (cancelled j) i = some early ∧
      Tasks.Step (driver p level minimum slice worker m) (.running j.pool) (.running u.pool) ∧
      Delivered p level minimum slice worker m (cancelled u) codes.ok ∧
      Delivered p level minimum slice worker m early codes.cancelled ∧
      early.main.permit = true ∧ (cancelled u).main.cancelled = true := by
  intro early
  have posted := Signal.signalled hit
  have after : u.pool.tasks.read 1 = some (.live 10 v) := by
    simp [posted.after,Signal.done,Tasks.Table.put,Ne.symm posted.worker,live]
  have wake : u.main = j.main.woken codes.ok := by
    simp [posted.wake,Cooperative.unpark,wait,empty]
  refine ⟨shifted wait hit,signalled hit,?_,?_,?_,?_⟩
  · apply deliver cover (show (cancelled u).pool.tasks.read 1 = _ from after) (.inl rfl) <;>
      simp [cancelled,wake,Cooperative.cancel,Cooperative.Meta.woken,empty,posted.target]
  · apply deliver cover (show early.pool.tasks.read 1 = _ from after) (.inr rfl) <;>
      simp [early,cancelled,Cooperative.cancel,Cooperative.unpark,wait,empty,
        Cooperative.Meta.woken,posted.target]
  · simp [early,cancelled,Cooperative.cancel,Cooperative.unpark,wait,empty,Cooperative.Meta.woken]
  simp [cancelled,wake,Cooperative.cancel,Cooperative.Meta.woken]

#print axioms race
end Interrupt
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
