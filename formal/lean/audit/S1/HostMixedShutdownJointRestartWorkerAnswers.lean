import HostMixedShutdownJointRestartWorkers

/-! A worker notification has the same effect on the two pools,
    including the unparked listener metadata. A worker's task meter
    excludes all extra spawn choices when transporting readiness. -/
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

theorem Match.copyPost (h : Match j d) (hit : Signal.notify p worker m j i = some u) :
    ∃ g, Signal.notify p worker m d i = some g ∧ Match u g := by
  have post := Signal.signalled hit
  obtain ⟨q,_,_,_,live,_⟩ := post.issued
  have also := (h.others i post.worker).symm.trans live
  let g : Signal.Joint := ⟨Signal.done d.pool i,Cooperative.unpark codes d.main⟩
  have next : Signal.notify p worker m d i = some g := by
    simp only [Signal.notify,also,live,h.main,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Calls.guarded,bne_iff_ne] at hit ⊢
    obtain ⟨a,workerId,run⟩ := hit
    refine ⟨a,workerId,?_⟩
    split at run <;> try contradiction
    obtain ⟨⟨c,data,state⟩,sent,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨z,retired,_⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,rfl⟩ := Signal.sent sent
    exact Option.bind_eq_some_iff.mpr ⟨(_,_,_),sent,Option.bind_eq_some_iff.mpr ⟨z,retired,rfl⟩⟩
  refine ⟨g,next,?_⟩
  constructor
  · rw [post.wake,h.main]
  · rw [post.after]; exact h.cells
  · rw [post.after]; exact h.cursor
  intro l other
  simp only [post.after,Signal.done,Tasks.Table.put,g,h.others l other]

theorem Match.answered (h : Match j d) (origin : Signal.Origins p worker m)
    (law : Duration.ListenerRules p worker m)
    (paid : Signal.Paid p worker j.pool xs) (rows : Rounds.Roster d.pool)
    (away : i ≠ 1) (live : j.pool.tasks.read i = some (.live tag v))
    (answered : Signal.Tree.answered p worker b m j i v = true) (budget : Raw.Budget) :
    Signal.Tree.answered p worker budget m d i v = true := by
  simp only [Signal.Tree.answered,Signal.Tree.suspended,beq_eq_false_iff_ne.mpr away,
    Bool.false_and,Bool.false_or,Bool.or_eq_true,Option.isSome_iff_exists,List.all_eq_true]
    at answered ⊢
  rcases answered with ⟨u,hit⟩|all
  · obtain ⟨_,next,_⟩ := h.copyPost hit
    exact .inl ⟨_,next⟩
  obtain ⟨pos,lt,_,tags⟩ := paid.rows.active live
  cases tags away
  have action := (paid.issued i (by omega) lt).localTurn law live
  have only : Listener.Segments.grants (m.dispatch v) = [false] := by
    generalize m.dispatch v = act at action ⊢
    cases act <;> first | rfl | contradiction
  obtain ⟨_,hit⟩ := all false (by simp [only])
  obtain ⟨_,_,next,_⟩ := h.copyTurn origin paid.rows rows away hit
  obtain ⟨g,mem,go⟩ := Signal.Tree.granted ((h.others i away).symm.trans live) next
  simp only [only,List.mem_singleton] at mem ⊢
  subst g
  exact .inr (fun _ eq => by subst_vars; exact ⟨_,go⟩)

#print axioms Match.copyPost
#print axioms Match.answered
end Interrupt.Restart
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
