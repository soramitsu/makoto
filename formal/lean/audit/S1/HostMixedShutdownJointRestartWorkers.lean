import HostMixedShutdownJointRestartFinite
import HostMixedShutdownJointPoll

/-! Relate two pools that differ only in the listener continuation.
    The shared registry, allocation cursor, cooperative metadata and
    every other task are identical. Replay an arbitrary other firing,
    with the same lock response and cell operations. -/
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

structure Match (j d : Signal.Joint) : Prop where
  main : j.main = d.main
  cells : j.pool.cells = d.pool.cells
  cursor : j.pool.tasks.next = d.pool.tasks.next
  others : ∀ i, i ≠ 1 → j.pool.tasks.read i = d.pool.tasks.read i

theorem Match.refl (j : Signal.Joint) : Match j j :=
  ⟨rfl,rfl,rfl,fun _ _ => rfl⟩

theorem Match.symm (h : Match j d) : Match d j :=
  ⟨h.main.symm,h.cells.symm,h.cursor.symm,fun i other => (h.others i other).symm⟩

theorem Match.replace (h : Match j d) (w : Mutex.Start) : Match (withParent j w) d :=
  ⟨h.main,h.cells,h.cursor,fun i other => by
    simp only [withParent,Tasks.Pool.resume,Tasks.Table.put,other,if_false]
    exact h.others i other⟩

theorem Match.aligned (h : Match j d) (slot : d.pool.tasks.read 1 = some (.live 10 w)) :
    d.pool = j.pool.resume 1 10 w := by
  have read : d.pool.tasks.read = (j.pool.resume 1 10 w).tasks.read := by
    funext i
    by_cases same : i = 1
    · subst i
      simp [slot,Tasks.Pool.resume,Tasks.Table.put]
    simp [Tasks.Pool.resume,Tasks.Table.put,same,h.others i same]
  change (⟨⟨d.pool.tasks.next,d.pool.tasks.read⟩,d.pool.cells⟩ : Mutex.Table) = _
  rw [read,← h.cells,← h.cursor]
  rfl

theorem Match.copyTurn (h : Match j d) (origin : Signal.Origins p worker m)
    (left : Rounds.Roster j.pool) (right : Rounds.Roster d.pool)
    (away : i ≠ 1) (hit : Signal.turn p worker m j i yes = some u) :
    ∃ allow g, Signal.turn p worker m d i allow = some g ∧ Match u g := by
  obtain ⟨same,tag,q,slot,_,ran⟩ := Signal.ordinary origin hit
  obtain ⟨_,old⟩ := left.parent
  obtain ⟨w,next⟩ := right.parent
  obtain ⟨z,fire,lag⟩ := Tasks.Local.other old left.cursor away ran w
  rw [← h.aligned next] at fire
  rw [h.others i away] at slot
  have replay {r : Mutex.Table}
      (go : Tasks.Fire m d.pool i tag (m.dispatch q) (.running r)) :
      ∃ allow, Signal.turn p worker m d i allow = some ⟨r,d.main⟩ := by
    obtain ⟨allow,found⟩ := Listener.Segments.recover origin go
    exact ⟨allow,by simp [Signal.turn,Signal.available,slot,away,found,guard]⟩
  cases lag with
  | same =>
    obtain ⟨allow,back⟩ := replay fire
    exact ⟨_,_,back,⟨same.trans h.main,rfl,rfl,fun _ _ => rfl⟩⟩
  | waiting =>
    obtain ⟨allow,back⟩ := replay fire
    exact ⟨_,_,back,⟨same.trans h.main,rfl,rfl,fun i ne => by
      simp [Tasks.Pool.resume,Tasks.Table.put,ne]⟩⟩

#print axioms Match.refl
#print axioms Match.symm
#print axioms Match.replace
#print axioms Match.aligned
#print axioms Match.copyTurn
end Interrupt.Restart
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
