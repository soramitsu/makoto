import HostTypedFollowLedger

/-! Carry the safety implication along both equivalences used by the
    actual release driver. Lowering the cursor and changing observation
    type preserve the control, auxiliary slots and ordinary call state. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex.Accept.WorkerTurn (Config Mem)
namespace Workers.Frames

variable {p : Schema.Program} {worker caller : Raw.Budget} {q v w : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}

variable {obs target : Machine.Obs} {x : Node obs} {base : Driver obs}
    {other : Driver target} {rename : Node obs → Node target}

open Tasks.Transport (Agrees)

theorem move (agree : Agrees rename base other)
    (keep : ∀ q, Ledger p worker (rename q) ↔ Ledger p worker q) :
    (Safe other (rename x) ↔ Safe base x) ∧
    (All p worker other (rename x) ↔ All p worker base x) := by
  have init : Tasks.Transport.state rename (Tasks.initial 10 x : PoolState obs) = Tasks.initial 10 (rename x) := by
    simp only [Tasks.initial,Tasks.Transport.state,Tasks.Transport.pool,Tasks.Transport.extendJobs]
    rfl
  unfold Safe All
  rw [← init]
  refine ⟨not_congr (Tasks.Transport.faults agree .invalid),?_,?_⟩
  · intro ok t path j away
    have reached : Tasks.Reachable other (Tasks.Transport.state rename (Tasks.initial 10 x))
        (.running (Tasks.Transport.pool rename t)) :=
      (Tasks.Transport.reached agree).mpr ⟨_,path,rfl⟩
    obtain ⟨active,retired⟩ := ok _ reached j away
    constructor
    · intro tag w slot
      obtain ⟨id,h⟩ := active tag (rename w) (Tasks.Transport.live.mpr ⟨_,slot,rfl⟩)
      exact ⟨id,(keep w).mp h⟩
    exact fun tag y slot => retired tag y (Tasks.Transport.done.mpr slot)
  · intro ok t path j away
    obtain ⟨s,reached,eq⟩ := (Tasks.Transport.reached agree).mp path
    cases s with
    | exit | fault => contradiction
    | running r =>
      cases eq
      obtain ⟨active,retired⟩ := ok _ reached j away
      constructor
      · intro tag w slot
        obtain ⟨z,hit,rfl⟩ := Tasks.Transport.live.mp slot
        obtain ⟨id,h⟩ := active tag z hit
        exact ⟨id,(keep z).mpr h⟩
      exact fun tag y slot => retired tag y (Tasks.Transport.done.mp slot)

theorem shifted {k : Nat} (room : k ≤ x.data.next) :
    let m := Constructor.machine p caller o (Offset.shift k base)
    let localDriver := Constructor.machine p caller (fun i => o (k+i)) base
    (Safe m x → All p worker m x) ↔
      (Safe localDriver (Offset.drop k x) → All p worker localDriver (Offset.drop k x)) := by
  have agree := Offset.constructor p caller o (Offset.shifted k base)
  have eq := move (p := p) (worker := worker) (x := Offset.drop k x) agree (fun _ => Iff.rfl)
  rw [Offset.restore room] at eq
  exact imp_congr eq.1 eq.2

theorem lifted (fixed : Observation.Closed m) :
    let lifted := Constructor.machine p caller o (Observation.lift obs m)
    let plain := Constructor.machine p caller o m
    (Safe lifted x → All p worker lifted x) ↔
      (Safe plain (Observation.node emptyObs x) → All p worker plain (Observation.node emptyObs x)) := by
  have agree := Observation.constructor p caller o (Observation.fixed (target := obs) fixed)
  have eq := move (p := p) (worker := worker) (x := x) agree (fun _ => Iff.rfl)
  exact (imp_congr eq.1 eq.2).symm

#print axioms move
#print axioms shifted
#print axioms lifted
end Workers.Frames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
