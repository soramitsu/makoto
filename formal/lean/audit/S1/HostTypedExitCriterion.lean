import HostTypedExitCollection
import HostMixedShutdownFinish

/-! For arbitrary auxiliary frames, reclaimed slots are characterized
    by the surviving references outside the two drop sites and by the
    presence of live workers. A checked listener decision clears both. -/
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


def Elsewhere (s : S1.Frame) (j : Nat) : Prop :=
  ∀ k, k < 48 → k ≠ 12 → k ≠ 17 → j ∉ Mutex.Lifetime.refs id (s k)

theorem remaining (drop : Listener.Positive.dropBoth f s = some t) :
    ClearOf t j ↔ Elsewhere s j := by
  obtain ⟨_,_,_,_,atom,mutex,keep⟩ := Listener.Positive.released drop
  constructor
  · intro clear k bound m a
    rw [← keep k a m]
    exact clear k bound
  intro free k bound
  by_cases a : k = 17
  · subst k; simp [atom,Mutex.Lifetime.refs]
  by_cases m : k = 12
  · subst k; simp [mutex,Mutex.Lifetime.refs]
  rw [keep k a m]
  exact free k bound m a

theorem Settlement.criterion (h : Settlement p r q s)
    (bound : 1 < r.tasks.next) (which : j = 1 ∨ j = 2) :
    (result r.cells (written r q s)).read j = none ↔ Idle r ∧ Elsewhere q.aux j := by
  obtain ⟨f,_,drop⟩ := h.drops
  rw [← remaining drop]
  constructor
  · intro absent
    refine ⟨?_,?_⟩
    · apply Classical.byContradiction
      intro busy
      obtain ⟨_,_,_,read,_⟩ := h.ledger
      rw [h.peer busy] at absent
      rcases which with rfl|rfl
      · cases read.mutex.symm.trans absent
      · cases read.counter.symm.trans absent
    intro k room seen
    exact (h.last j which).mp absent ⟨1,10,{q with aux := s},k,bound,rfl,room,seen⟩
  rintro ⟨idle,clear⟩
  apply (h.last j which).mpr
  intro retained
  obtain ⟨i,tag,v,_,ne,live,_⟩ := onlyWorker clear retained
  exact idle i tag v ne live

theorem checkedChoice {v : Start} {body : Raw.Block} {z : Spans}
    {fd : Int} {cap total : Nat} {b : Raw.Budget}
    (choice : Choice p f body z v fd cap total true)
    (layout : Layout p f body z) (time : v.ctrl.ticks + 4 ≤ b.steps) :
    Listener.Positive.finish p b v = some (.ret (number 0 .U8)) ∧
    Listener.Positive.dropBoth f v.aux = some (droppedSlots v) ∧
    (∀ i, ClearOf (droppedSlots v) i) ∧
    (∀ i, Elsewhere v.aux i) ∧
    (∀ (a : Mutex.Table), Idle a →
      result a.cells (written a v (droppedSlots v)) = (a.cells.put 2 none).put 1 none) := by
  have drop := choice.released layout
  have clear (i : Nat) : ClearOf (droppedSlots v) i := clearAfter choice.held drop
  exact ⟨choice.finish layout time,drop,clear,fun i => (remaining drop).mp (clear i),
    fun _ idle => aloneOfClear (fun i _ => clear i) idle⟩

#print axioms remaining
#print axioms Settlement.criterion
#print axioms checkedChoice
end ExitFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
