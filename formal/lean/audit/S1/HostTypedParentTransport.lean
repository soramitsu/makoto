import HostTypedParentDriver

/-! Transport the listener result to the original cursor and observation
    family. The cursor offset does not enter the owner or store projection. -/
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
namespace ListenerFrames

open Makoto.S1.Cooperative.Network
open Passage.Frontier
open HostReserve.VC (actual)
variable {p : Schema.Program} {worker caller : Raw.Budget}
    {level minimum slice : Nat} {m : Mutex.Machine} {o : Heap.Oracle}
    {obs target : Machine.Obs} {x y : Node obs} {pick : Profiles.Policy}
    {a : HostReserve.VC.Input} {bs : List UInt8} {ids : List Nat} {fid : Nat}
    {drivers : Coverage.Drivers}

variable {base : Driver obs} {other : Driver target} {rename : Node obs → Node target}

def Ledger (p : Schema.Program) (x y : Node obs) :=
  y.data.stock = x.data.stock ∧
  (Calls.engine.books y.data.host.calls).Perm (Calls.engine.books x.data.host.calls) ∧
  (Calls.shape p x.data.host.calls = true → Calls.shape p y.data.host.calls = true)

def Holds (p : Schema.Program) (base : Driver obs) (x : Node obs) :=
  ∀ t, Tasks.Reachable base (Tasks.initial 10 x) (.running t) →
    t.cells.Valid (fun _ c => Cell c) ∧
    ∃ y, t.tasks.read 1 = some (.live 10 y) ∧ Ledger p x y

theorem move (agree : Tasks.Transport.Agrees rename base other)
    (keep : ∀ q v, Ledger p (rename q) (rename v) ↔ Ledger p q v) :
    Holds p other (rename x) ↔ Holds p base x := by
  have init : Tasks.Transport.state rename (Tasks.initial 10 x : PoolState obs) =
      Tasks.initial 10 (rename x) := by
    simp only [Tasks.initial,Tasks.Transport.state,Tasks.Transport.pool,Tasks.Transport.extendJobs]
    rfl
  unfold Holds
  rw [← init]
  constructor
  · intro h t run
    have ran : Tasks.Reachable other (Tasks.Transport.state rename (Tasks.initial 10 x))
        (.running (Tasks.Transport.pool rename t)) :=
      (Tasks.Transport.reached agree).mpr ⟨_,run,rfl⟩
    obtain ⟨cells,_,read,old⟩ := h _ ran
    obtain ⟨z,hit,rfl⟩ := Tasks.Transport.live.mp read
    exact ⟨cells,z,hit,(keep x z).mp old⟩
  intro h t run
  obtain ⟨s,ran,eq⟩ := (Tasks.Transport.reached agree).mp run
  cases s with
  | exit | fault => contradiction
  | running r =>
    cases eq
    obtain ⟨cells,z,hit,old⟩ := h _ ran
    exact ⟨cells,rename z,Tasks.Transport.live.mpr ⟨_,hit,rfl⟩,(keep x z).mpr old⟩

theorem shifted {k : Nat} (room : k ≤ x.data.next) :
    let m := Constructor.machine p caller o (Offset.shift k base)
    let localDriver := Constructor.machine p caller (fun i => o (k+i)) base
    Holds p m x ↔ Holds p localDriver (Offset.drop k x) := by
  have agree := Offset.constructor p caller o (Offset.shifted k base)
  have eq := move (p := p) (x := Offset.drop k x) agree (fun _ _ => Iff.rfl)
  rw [Offset.restore room] at eq
  exact eq

theorem lifted (fixed : Observation.Closed m) :
    let lifted := Constructor.machine p caller o (Observation.lift obs m)
    let plain := Constructor.machine p caller o m
    Holds p lifted x ↔ Holds p plain (Observation.node emptyObs x) := by
  have agree := Observation.constructor p caller o (Observation.fixed (target := obs) fixed)
  exact (move (p := p) (x := x) agree (fun _ _ => Iff.rfl)).symm

theorem liftedSource (ok : check p = true) (accepted : Observation.accepts p = true)
    (room : a.next ≤ x.data.next) :
    let d := Workers.Frames.scheduled p pick minimum slice worker obs a
    Holds p (Constructor.machine p a.budget o d) x := by
  apply (shifted room).mpr
  apply (lifted (closure accepted {a with next := 0})).mpr
  simp only [reference,Interrupt.serviceAt,Interrupt.through]
  intro t run
  obtain ⟨cells,_,y,active,proof⟩ := scheduled ok run
  exact ⟨cells,y,active,proof.stock,proof.books,proof.typed⟩

#print axioms move
#print axioms shifted
#print axioms lifted
#print axioms liftedSource
end ListenerFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
