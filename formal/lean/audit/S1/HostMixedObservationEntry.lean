import HostMixedObservationScan

/-! Retape each request and constructor action, preserving the exact
    possible steps in either direction under driver agreement. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {bs : List UInt8}
    {b : Raw.Budget} {obs target other : Machine.Obs} {o : Heap.Oracle}
    {s : HostBox.Memory obs} {stmt : StmtKind} {c : Raw.Config Raw.Window}

open Tasks.Transport (Agrees)
variable {m : Driver obs} {d : Driver target}

def retape (target : Machine.Obs) (a : HostBox.Request obs) : HostBox.Request target :=
  {a with tape := tape target a.tape}

theorem enterAt (target : Machine.Obs) (ok : accepts p = true) (a : HostBox.Request obs) :
    Dispatch.start p (retape target a) = raised target (Dispatch.start p a) := by
  unfold Dispatch.start
  simp only [retape]
  split
  · rfl
  split
  · split
    · rename_i t _
      exact evaluation target ok _ a.budget a.oracle _ _ (HostBox.start a _ t)
    rfl
  rfl

theorem readAt (read : Raw.decodeAll bs = some p) (ok : accepts p = true)
    (target : Machine.Obs) (a : HostBox.Request obs) :
    Dispatch.read bs (retape target a) = raised target (Dispatch.read bs a) := by
  simp only [Dispatch.read,EchoLock.decodeExact,read,enterAt target ok]

theorem constructor (p : Schema.Program) (b : Raw.Budget) (o : Heap.Oracle)
    (h : Agrees (node target) m d) :
    Agrees (node target) (machine p b o m) (machine p b o d) := by
  refine ⟨fun q => ?_,h.wrap⟩
  have mk : make p b (node target q) = make p b q := rfl
  have wr : wrapper p b (node target q) = wrapper p b q := rfl
  simp only [machine,driver,Constructor.fallback,mk,wr,h.dispatch]
  split
  · rfl
  split <;> rfl

theorem job {x : PoolState obs} (h : Agrees (node target) m d) :
    JobSafe d (Tasks.Transport.state (node target) x) ↔ JobSafe m x := by
  cases x with
  | running r =>
    have go := Tasks.Transport.progress (src := .running r) h
    simpa [JobSafe,Tasks.Transport.state] using go
  | exit v => simp [JobSafe,Tasks.Transport.state]
  | fault why => simp [JobSafe,Tasks.Transport.state]

theorem replay {x : PoolState obs} (h : Agrees (node target) m d) :
    After d (Tasks.Transport.state (node target) x) (JobSafe d) ↔ After m x (JobSafe m) := by
  constructor
  · intro all y reached
    exact (job h).mp (all _ ((Tasks.Transport.reached h).mpr ⟨_,reached,rfl⟩))
  intro all z path
  obtain ⟨_,reached,rfl⟩ := (Tasks.Transport.reached h).mp path
  exact (job h).mpr (all _ reached)
#print axioms enterAt
#print axioms readAt
#print axioms constructor
#print axioms job
#print axioms replay
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
