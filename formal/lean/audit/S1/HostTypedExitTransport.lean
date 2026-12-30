import HostTypedExitPublication

/-! Core control and auxiliary slots are unchanged by allocation
    offsets and observation transport. Move the checked exit proof
    back to the actual rows without transporting any allocator state. -/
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
namespace ExitFrames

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


def Observed (p : Schema.Program) (ctrl : Config) (aux : S1.Frame) :=
  ∃ v : Start, v.ctrl = ctrl ∧ v.aux = aux ∧ ∃ b c s, Listener.Positive.Ended p b v c s

def Outcome (p : Schema.Program) (base : Driver obs) (x : Node obs) :=
  ∀ r, Tasks.Reachable base (Tasks.initial 10 x) (.running r) →
    ∀ y, r.tasks.read 1 = some (.live 10 y) → base.dispatch y = .ret (number 0 .U8) →
      Observed p y.ctrl y.aux ∧ ∃ rx tx n, SharedFrames.Reading r.cells rx tx n

theorem handoff {service req : HostBox.Request emptyObs} {v : Start}
    (program : echo bs = some p) (ok : Publication.checked p worker slice = true)
    (id : req.fid = 10) (args : req.args = []) (depth : 1 < req.budget.depth)
    (same : req.budget.depth = service.budget.depth) (hit : Dispatch.start p req = .handoff v) :
    Outcome p
      (Workers.Frames.system p service req.budget.depth minimum slice worker req.budget req.oracle) v := by
  obtain ⟨_,read,_,front,_⟩ := Publication.handoff (minimum := minimum)
    program ok id args depth same hit
  have cell := Passage.Frontier.ListenerSteps.initialCell program ok id args depth hit _ read
  intro t run q parent success
  exact ⟨⟨q,rfl,rfl,source success⟩,published front cell run parent success⟩

theorem move (agree : Tasks.Transport.Agrees rename base other)
    (keep : ∀ q, (rename q).ctrl = q.ctrl ∧ (rename q).aux = q.aux) :
    Outcome p other (rename x) ↔ Outcome p base x := by
  have init : Tasks.Transport.state rename (Tasks.initial 10 x : PoolState obs) =
      Tasks.initial 10 (rename x) := by
    simp only [Tasks.initial,Tasks.Transport.state,Tasks.Transport.pool,Tasks.Transport.extendJobs]
    rfl
  unfold Outcome
  rw [← init]
  constructor
  · intro h r run q parent success
    have ok : other.dispatch (rename q) = .ret (number 0 .U8) := by
      rw [agree.dispatch,success]
      rfl
    obtain ⟨seen,read⟩ := h _ (SharedFrames.mapRun agree run) _
      (Tasks.Transport.live.mpr ⟨_,parent,rfl⟩) ok
    rw [(keep q).1,(keep q).2] at seen
    exact ⟨seen,read⟩
  intro h t run y parent success
  obtain ⟨r,seen,rfl⟩ := SharedFrames.unmap agree run
  obtain ⟨q,live,rfl⟩ := Tasks.Transport.live.mp parent
  rw [agree.dispatch] at success
  have ok : base.dispatch q = .ret (number 0 .U8) := by
    cases step : base.dispatch q <;> rw [step] at success <;> try contradiction
    simpa only [Tasks.Transport.action,Tasks.Action.ret.injEq] using success
  rw [(keep q).1,(keep q).2]
  exact h r seen q live ok

theorem shifted {k : Nat} (room : k ≤ x.data.next) :
    let m := Constructor.machine p caller o (Offset.shift k base)
    let localDriver := Constructor.machine p caller (fun i => o (k+i)) base
    Outcome p m x ↔ Outcome p localDriver (Offset.drop k x) := by
  have agree := Offset.constructor p caller o (Offset.shifted k base)
  have eq := move (p := p) (x := Offset.drop k x) agree (fun _ => ⟨rfl,rfl⟩)
  rw [Offset.restore room] at eq
  exact eq

theorem lifted (fixed : Observation.Closed m) :
    let lifted := Constructor.machine p caller o (Observation.lift obs m)
    let plain := Constructor.machine p caller o m
    Outcome p lifted x ↔ Outcome p plain (Observation.node emptyObs x) := by
  have agree := Observation.constructor p caller o (Observation.fixed (target := obs) fixed)
  exact (move (x := x) agree (fun _ => ⟨rfl,rfl⟩)).symm


#print axioms handoff
#print axioms move
#print axioms shifted
#print axioms lifted
end ExitFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
