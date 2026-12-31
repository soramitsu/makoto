import HostTypedExitRights

/-! At either shutdown frame the two drops remove both cells exactly
    when no worker is live. Completed task records need no deletion. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept Mutex.Accept.Continuous
open Mutex (Start)
namespace ExitFrames

variable {obs : Machine.Obs} {p : Schema.Program} {f : Func}
    {q : Node obs} {r : Pool obs} {s t : S1.Frame} {j : Nat}

theorem aloneOfClear (clear : ∀ j, j = 1 ∨ j = 2 → ClearOf s j)
    (idle : Idle r) :
    result r.cells (written r q s) = (r.cells.put 2 none).put 1 none := by
  have final (i : Nat) (which : i = 1 ∨ i = 2) :
      (view obs i).count (written r q s) i = 0 := by
    apply empty
    intro held
    obtain ⟨k,tag,v,_,ne,live,_⟩ := onlyWorker (clear i which) held
    exact idle k tag v ne live
  simp only [result,after,if_pos (final 1 (.inl rfl)),if_pos (final 2 (.inr rfl))]

theorem Settlement.vacant (h : Settlement p r q s) (frame : Closing q.aux) :
    ClearOf s j := by
  obtain ⟨_,_,drop⟩ := h.drops
  exact clearAfter frame drop

theorem Settlement.collect (h : Settlement p r q s) (frame : Closing q.aux)
    (idle : Idle r) :
    result r.cells (written r q s) = (r.cells.put 2 none).put 1 none :=
  aloneOfClear (fun _ _ => h.vacant frame) idle

theorem Settlement.lastAt (h : Settlement p r q s) (frame : Closing q.aux)
    (which : j = 1 ∨ j = 2) :
    (result r.cells (written r q s)).read j = none ↔ Idle r := by
  constructor
  · intro absent
    apply Classical.byContradiction
    intro busy
    obtain ⟨_,_,_,read,_⟩ := h.ledger
    rw [h.peer busy] at absent
    rcases which with rfl|rfl
    · cases read.mutex.symm.trans absent
    · cases read.counter.symm.trans absent
  intro idle
  rw [h.collect frame idle]
  rcases which with rfl|rfl <;> rfl

theorem Settlement.survivors (h : Settlement p r q s) (frame : Closing q.aux)
    (which : j = 1 ∨ j = 2) :
    WorkerHolds r j ↔ ¬ Idle r := by
  constructor
  · rintro ⟨k,tag,v,_,ne,live,_⟩ idle
    exact idle k tag v ne live
  intro busy
  apply onlyWorker (q := q) (h.vacant frame)
  apply Classical.byContradiction
  intro gone
  exact busy ((h.lastAt frame which).mp ((h.last j which).mpr gone))

#print axioms aloneOfClear
#print axioms Settlement.vacant
#print axioms Settlement.collect
#print axioms Settlement.lastAt
#print axioms Settlement.survivors
end ExitFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
