import HostTypedSharedPublication

/-! The table of cells is shared by the original and projected
    schedules. Transport both a prefix and any of its extensions
    before applying the lifetime and monotonicity conclusions. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex (Start)
open Mutex.Accept.WorkerTurn (Config Mem)
namespace SharedFrames

open Makoto.S1.Cooperative.Network
open Passage.Frontier
open HostReserve.VC (actual)
variable {p : Schema.Program} {worker caller : Raw.Budget}
    {level minimum slice : Nat} {m : Mutex.Machine} {o : Heap.Oracle}
    {obs target : Machine.Obs} {x y : Node obs} {pick : Profiles.Policy}
    {a : HostReserve.VC.Input} {bs : List UInt8} {ids : List Nat} {fid : Nat}
    {drivers : Coverage.Drivers}

variable {base : Driver obs} {other : Driver target} {rename : Node obs → Node target}
    {r t : Pool obs}

def Snapshot (r : Pool obs) :=
  Dense r.cells ∧ Phase r

def Continues (r t : Pool obs) :=
  Retains r.cells t.cells ∧ Grows r.cells t.cells

theorem snapshot : Snapshot (Tasks.Transport.pool rename r) ↔ Snapshot r := by
  simp [Snapshot,Phase,Tasks.Transport.pool,Tasks.Transport.jobs]

theorem exactHeld : Held base x ↔ ∀ r,
    Tasks.Reachable base (Tasks.initial 10 x) (.running r) →
      Snapshot r ∧ ∀ t, Tasks.Reachable base (.running r) (.running t) → Continues r t := by
  constructor
  · intro h r run
    obtain ⟨dense,kept⟩ := h.1 _ run
    obtain ⟨phase,monotone⟩ := h.2 _ run
    exact ⟨⟨dense,phase⟩,fun _ later => ⟨kept _ later,monotone _ later⟩⟩
  intro h
  exact ⟨fun _ run => ⟨(h _ run).1.1,fun _ later => ((h _ run).2 _ later).1⟩,
    fun _ run => ⟨(h _ run).1.2,fun _ later => ((h _ run).2 _ later).2⟩⟩

theorem mapRun {s : PoolState obs} (agree : Tasks.Transport.Agrees rename base other)
    (run : Tasks.Reachable base s (.running t)) :
    Tasks.Reachable other (Tasks.Transport.state rename s)
      (.running (Tasks.Transport.pool rename t)) :=
  (Tasks.Transport.reached agree).mpr ⟨_,run,rfl⟩

theorem unmap {s : PoolState obs} {u : Pool target}
    (agree : Tasks.Transport.Agrees rename base other)
    (run : Tasks.Reachable other (Tasks.Transport.state rename s) (.running u)) :
    ∃ t, Tasks.Reachable base s (.running t) ∧ Tasks.Transport.pool rename t = u := by
  obtain ⟨z,path,eq⟩ := (Tasks.Transport.reached agree).mp run
  cases z with
  | exit | fault => contradiction
  | running t => exact ⟨t,path,Tasks.State.running.inj eq⟩

theorem move (agree : Tasks.Transport.Agrees rename base other) :
    Held other (rename x) ↔ Held base x := by
  have init : Tasks.Transport.state rename (Tasks.initial 10 x : PoolState obs) =
      Tasks.initial 10 (rename x) := by
    simp only [Tasks.initial,Tasks.Transport.state,Tasks.Transport.pool,Tasks.Transport.extendJobs]
    rfl
  rw [exactHeld,exactHeld,← init]
  constructor
  · intro h r run
    obtain ⟨now,future⟩ := h _ (mapRun agree run)
    exact ⟨snapshot.mp now,fun _ later => future _ (mapRun agree later)⟩
  intro h t run
  obtain ⟨r,seen,rfl⟩ := unmap agree run
  obtain ⟨now,future⟩ := h r seen
  refine ⟨snapshot.mpr now,?_⟩
  intro u later
  obtain ⟨_,path,rfl⟩ := unmap (s := .running r) agree later
  exact future _ path

theorem shifted {k : Nat} (room : k ≤ x.data.next) :
    let m := Constructor.machine p caller o (Offset.shift k base)
    let localDriver := Constructor.machine p caller (fun i => o (k+i)) base
    Held m x ↔ Held localDriver (Offset.drop k x) := by
  have agree := Offset.constructor p caller o (Offset.shifted k base)
  have eq := move (x := Offset.drop k x) agree
  rw [Offset.restore room] at eq
  exact eq

theorem lifted (fixed : Observation.Closed m) :
    let lifted := Constructor.machine p caller o (Observation.lift obs m)
    let plain := Constructor.machine p caller o m
    Held lifted x ↔ Held plain (Observation.node emptyObs x) := by
  have agree := Observation.constructor p caller o (Observation.fixed (target := obs) fixed)
  exact (move (x := x) agree).symm

#print axioms snapshot
#print axioms exactHeld
#print axioms mapRun
#print axioms unmap
#print axioms move
#print axioms shifted
#print axioms lifted
end SharedFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
