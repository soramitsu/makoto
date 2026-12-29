import HostMixedOrigin

/-! Carry every scheduler step, exit, block and fault from the
    relative handoff table to the absolute one and back. The parent
    continues to use the original entry budget and allocation oracle. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 8192


namespace Startup.Offset
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Tasks.Transport (Agrees action)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {b : Raw.Budget}
    {q u : Mutex.Start} {k n : Nat} {o : Heap.Oracle} {obs : Machine.Obs} {m d : Driver obs}
    {a : HostBox.Request emptyObs} {s : Clock.Setup} {worker : Raw.Budget}


theorem job {x : PoolState obs} (h : Agrees (add k) m d) :
    JobSafe d (Tasks.Transport.state (add k) x) ↔ JobSafe m x := by
  cases x with
  | running r =>
    have go := Tasks.Transport.progress (src := .running r) h
    simpa [JobSafe,Tasks.Transport.state] using go
  | exit v => simp [JobSafe,Tasks.Transport.state]
  | fault why => simp [JobSafe,Tasks.Transport.state]

theorem replay {x : PoolState obs} (h : Agrees (add k) m d) :
    After d (Tasks.Transport.state (add k) x) (JobSafe d) ↔ After m x (JobSafe m) := by
  constructor
  · intro all y reached
    exact (job h).mp (all _ ((Tasks.Transport.reached h).mpr ⟨_,reached,rfl⟩))
  intro all z path
  obtain ⟨_,reached,rfl⟩ := (Tasks.Transport.reached h).mp path
  exact (job h).mpr (all _ reached)

theorem transferred [Meaning] (ready : Clock.Ready bs p a s) (room : 28 < n)
    (slot : p.fns[10]? = some f) (out : f.ensures = []) (m : Mutex.Machine) :
    Coverage.Result p (recap a n) f (shift a.next m) true (Dispatch.read bs (recap a n)) ↔
      let base := machine p (recap a n).budget (origin a).oracle m
      After base (.running (Clock.pool (drop a.next s.initial))) (JobSafe base) := by
  have h := constructor p (recap a n).budget a.oracle (shifted a.next m)
  have law := replay (x := .running (Clock.pool (drop a.next s.initial))) h
  rw [Tasks.Transport.state,starts,restore (Nat.le_of_eq (initial ready).symm)] at law
  exact (ready.fromHandoff room slot out _).trans law

theorem matched [Meaning] {t : Clock.Setup}
    (ready : Clock.Ready bs p a s) (normal : Clock.Ready bs p (origin a) t)
    (same : drop a.next s.initial = t.initial)
    (slot : p.fns[10]? = some f) (out : f.ensures = []) (m : Mutex.Machine) :
    Coverage.Result p (recap a n) f (shift a.next m) true (Dispatch.read bs (recap a n)) ↔
      Coverage.Result p (recap (origin a) n) f m true (Dispatch.read bs (recap (origin a) n)) := by
  by_cases room : 28 < n
  · rw [transferred ready room slot out,normal.fromHandoff room slot out,same]
    rfl
  obtain ⟨_,_,left⟩ := ready.early (Nat.le_of_not_lt room)
  obtain ⟨_,_,right⟩ := normal.early (Nat.le_of_not_lt room)
  rw [left,right]
  exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩

#print axioms job
#print axioms replay
#print axioms transferred
#print axioms matched
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
