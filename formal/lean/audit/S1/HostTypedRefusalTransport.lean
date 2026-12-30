import HostTypedRefusalDriver

/-! The decoded operations, argument store and ownership slots
    survive the two transformations used by the released driver. -/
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
namespace RefusalFrames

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



variable {q c : Node obs} {k : Option Nat → Node obs} {socketId waiterId : Int}

def Keeps (rename : Node obs → Node target) :=
  ∀ q, (rename q).ctrl = q.ctrl ∧ (rename q).aux = q.aux ∧
    (rename q).data.host.calls = q.data.host.calls

theorem transport (keep : Keeps rename) :
    Capture p (rename q) (rename c) (rename ∘ k) socketId waiterId ↔
    Capture p q c k socketId waiterId := by
  have ctrl := fun q => (keep q).1
  have aux := fun q => (keep q).2.1
  have calls := fun q => (keep q).2.2
  constructor
  · rintro ⟨slots,conn,index,free,ordinary,shared,code,back,run⟩
    simp only [Function.comp_apply,store,ctrl,aux,calls] at slots conn index free ordinary shared back run
    exact ⟨slots,conn,index,free,ordinary,shared,code,back,run⟩
  rintro ⟨slots,conn,index,free,ordinary,shared,code,back,run⟩
  refine ⟨?_,?_,?_,?_,?_,?_,code,?_,?_⟩ <;>
    simp only [Function.comp_apply,store,ctrl,aux,calls] <;> assumption

def Rule (p : Schema.Program) (q : Node obs) :
    Tasks.Action (Node obs) Raw.Full.Value Raw.Full.Fault → Prop
  | .spawn tag child k => tag = 14 ∧ ∃ x y, Capture p q child k x y
  | _ => True

def Covered (p : Schema.Program) (base : Driver obs) (x : Node obs) :=
  ∀ r, Tasks.Reachable base (Tasks.initial 10 x) (.running r) →
    ∀ q, r.tasks.read 1 = some (.live 10 q) → Rule p q (base.dispatch q)

theorem move (agree : Tasks.Transport.Agrees rename base other)
    (keep : Keeps rename) :
    Covered p other (rename x) ↔ Covered p base x := by
  have init : Tasks.Transport.state rename (Tasks.initial 10 x : PoolState obs) =
      Tasks.initial 10 (rename x) := by
    simp only [Tasks.initial,Tasks.Transport.state,Tasks.Transport.pool,Tasks.Transport.extendJobs]
    rfl
  have same (q : Node obs) :
      Rule p (rename q) (other.dispatch (rename q)) ↔ Rule p q (base.dispatch q) := by
    rw [agree.dispatch]
    cases base.dispatch q <;> try exact Iff.rfl
    simp only [Tasks.Transport.action,Rule,transport keep]
  unfold Covered
  rw [← init]
  constructor
  · intro h r run q active
    exact (same q).mp (h _ (SharedFrames.mapRun agree run) _
      (Tasks.Transport.live.mpr ⟨_,active,rfl⟩))
  intro h t run y active
  obtain ⟨r,seen,rfl⟩ := SharedFrames.unmap agree run
  obtain ⟨q,live,rfl⟩ := Tasks.Transport.live.mp active
  exact (same q).mpr (h _ seen q live)

theorem shifted {k : Nat} (room : k ≤ x.data.next) :
    let m := Constructor.machine p caller o (Offset.shift k base)
    let localDriver := Constructor.machine p caller (fun i => o (k+i)) base
    Covered p m x ↔ Covered p localDriver (Offset.drop k x) := by
  have agree := Offset.constructor p caller o (Offset.shifted k base)
  have eq := move (p := p) (x := Offset.drop k x) agree (fun _ => ⟨rfl,rfl,rfl⟩)
  rw [Offset.restore room] at eq
  exact eq

theorem lifted (fixed : Observation.Closed m) :
    let lifted := Constructor.machine p caller o (Observation.lift obs m)
    let plain := Constructor.machine p caller o m
    Covered p lifted x ↔ Covered p plain (Observation.node emptyObs x) := by
  have agree := Observation.constructor p caller o (Observation.fixed (target := obs) fixed)
  exact (move (x := x) agree (fun _ => ⟨rfl,rfl,rfl⟩)).symm



theorem driver {service : HostBox.Request emptyObs} {v : Start} :
    Covered p (Workers.Frames.system p service level minimum slice worker caller o) v := by
  intro r run q live
  have good := source (p := p) (q := q) (level := level) (minimum := minimum) (slice := slice)
    (worker := worker) (caller := caller) (o := o) (service := service)
  generalize (Workers.Frames.system p service level minimum slice worker caller o).dispatch q = op
    at good ⊢
  cases op <;> exact good

#print axioms transport
#print axioms move
#print axioms shifted
#print axioms lifted
#print axioms driver
end RefusalFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
