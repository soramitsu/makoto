import HostMixedShutdownWorkerLatestExit

/-! A checked ordinary prefix transports the first lock or increment
    found in its continuation, including the complete search offset. -/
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


theorem shiftLock {fuel start index : Nat} (found : find p g b fuel start c m = some (.lock index))
    (extra prior : Nat) :
    find p g b (fuel+extra) (start+prior) c m = some (.lock (index+prior)) := by
  induction fuel generalizing c m start with
  | zero => contradiction
  | succ fuel ih =>
    rw [Nat.succ_add,find]
    rw [find] at found
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.not_eq_true'] at found
    obtain ⟨_,room,hit⟩ := found
    simp only [room,Bool.not_false,guard,ite_true,Option.bind_eq_bind,pure,Option.bind_some]
    have tail : ∀ z v, find p g b fuel (start+1) z v = some (.lock index) →
        find p g b (fuel+extra) (start+prior+1) z v = some (.lock (index+prior)) := by
      intro z v good
      rw [Nat.add_right_comm]
      exact ih good
    split at hit <;> rename_i ok <;> simp only [ok,if_true] <;>
      repeat' first | exact tail _ _ hit | split at hit <;> try contradiction
    all_goals cases hit <;> rfl


structure Before (p : Schema.Program) (g : Func) (b : Raw.Budget)
    (n : Nat) (w q : Start) : Prop where
  path : Segment p g b n w.ctrl w.data.host q.ctrl q.data.host
  declared : p.fns[7]? = some g
  actor : w.ctrl.live.fid = q.ctrl.live.fid
  held : w.aux = q.aux
  same : ∀ c m, Buffer.update w c m = Buffer.update q c m
  enough : n + (Raw.rank b q.ctrl+1) ≤ Raw.rank b w.ctrl+1

variable {i : Nat}

theorem Before.lockAt (h : Before p g b n w q)
    (hit : locate p b q = some (.lock i)) :
    locate p b w = some (.lock (i+n)) := by
  obtain ⟨fuel,more⟩ := Nat.exists_eq_add_of_le h.enough
  rw [Nat.add_assoc] at more
  rw [locate,h.declared] at hit ⊢
  change find p g b (Raw.rank b q.ctrl+1) 0 q.ctrl q.data.host = _ at hit
  change find p g b (Raw.rank b w.ctrl+1) 0 w.ctrl w.data.host = _
  rw [more,h.path.search]
  exact shiftLock hit fuel n

theorem Before.addAt (h : Before p g b n w q)
    (hit : locate p b q = some (.add i)) :
    locate p b w = some (.add (i+n)) := by
  obtain ⟨fuel,more⟩ := Nat.exists_eq_add_of_le h.enough
  rw [Nat.add_assoc] at more
  rw [locate,h.declared] at hit ⊢
  change find p g b (Raw.rank b q.ctrl+1) 0 q.ctrl q.data.host = _ at hit
  change find p g b (Raw.rank b w.ctrl+1) 0 w.ctrl w.data.host = _
  rw [more,h.path.search]
  exact shift hit fuel n

#print axioms shiftLock
#print axioms Before.lockAt
#print axioms Before.addAt
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
