import HostMixedShutdownWorkerClosing

/-! Lift the first recognized atomic call to the longer search at
    activation. Additional fuel and the prior turn offset preserve
    the computation, including the exact continuation index. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

namespace Walk
variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}
    {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {c d e : Config} {m u v : Mem} {n r : Nat}

theorem shift {fuel start index : Nat} (found : find p g b fuel start c m = some (.add index))
    (extra prior : Nat) :
    find p g b (fuel+extra) (start+prior) c m = some (.add (index+prior)) := by
  induction fuel generalizing c m start with
  | zero => contradiction
  | succ fuel ih =>
    rw [Nat.succ_add,find]
    rw [find] at found
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.not_eq_true'] at found
    obtain ⟨_,room,hit⟩ := found
    simp only [room,Bool.not_false,guard,ite_true,Option.bind_eq_bind,pure,Option.bind_some]
    have tail : ∀ z v, find p g b fuel (start+1) z v = some (.add index) →
        find p g b (fuel+extra) (start+prior+1) z v = some (.add (index+prior)) := by
      intro z v good
      rw [Nat.add_right_comm]
      exact ih good
    split at hit <;> rename_i ok <;> simp only [ok,if_true] <;>
      repeat' first | exact tail _ _ hit | split at hit <;> try contradiction
    all_goals cases hit <;> rfl

theorem locateAt (h : Layout p g body sp b x y w)
    (journey : Segment p g b 19 w.ctrl w.data.host (closing w body x t).ctrl (after w x t))
    (hit : locate p b (closing w body x t) = some (.add 2)) :
    locate p b w = some (.add 21) := by
  let a := closing w body x t
  have room := h.room
  have budget : Raw.rank b a.ctrl + 1 ≤ Raw.rank b w.ctrl + 1 - 19 := by
    have start : w.ctrl.ticks = 1 := by rw [h.ctrl];rfl
    have same : Raw.charge w.ctrl = Raw.charge a.ctrl := by
      unfold Raw.charge
      have bill : Raw.bill w.ctrl.live = 3 := by rw [h.ctrl];rfl
      rw [bill]
      rfl
    rw [Raw.rank,Raw.rank,start,same,show a.ctrl.ticks = 17 from rfl]
    omega
  obtain ⟨extra,more⟩ := Nat.exists_eq_add_of_le budget
  rw [locate,h.point.receive.worker] at hit ⊢
  change find p g b (Raw.rank b a.ctrl+1) 0 a.ctrl (after w x t) = some (.add 2) at hit
  change find p g b (Raw.rank b w.ctrl+1) 0 w.ctrl w.data.host = _
  have count : Raw.rank b w.ctrl+1 = 19+(Raw.rank b a.ctrl+1+extra) := by omega
  rw [count,journey.search]
  exact shift hit extra 19

#print axioms shift
#print axioms locateAt
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
