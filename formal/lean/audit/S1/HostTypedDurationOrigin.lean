import HostTypedDurationReplies

/-! The worker callbacks and both listener replies cover every
    enabled step. Transport this fact to the original observation
    type and allocation offset through local choice. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept Mutex.Accept.Continuous
namespace Deadlines
open Makoto.S1.Cooperative.Network
open Passage.Frontier
open HostReserve.VC (actual)
variable {p : Schema.Program} {worker caller : Raw.Budget}
    {level minimum slice : Nat} {m : Mutex.Machine} {o : Heap.Oracle}
    {obs : Machine.Obs} {x : Node obs} {pick : Profiles.Policy}
    {a : HostReserve.VC.Input} {bs : List UInt8} {ids : List Nat} {fid : Nat}
    {drivers : Coverage.Drivers} {test : Raw.Full.Value → Prop}

variable {base : Driver obs}
theorem shifted {k : Nat} (room : k ≤ x.data.next) :
    let m := Constructor.machine p caller o (Offset.shift k base)
    let localDriver := Constructor.machine p caller (fun i => o (k+i)) base
    Tasks.Duration.Choice m test (Tasks.initial 10 x) ↔
      Tasks.Duration.Choice localDriver test (Tasks.initial 10 (Offset.drop k x)) := by
  have agree := Offset.constructor p caller o (Offset.shifted k base)
  have eq := Tasks.Duration.start (test := test) (i := 10) (q := Offset.drop k x) agree
  rw [Offset.restore room] at eq
  exact eq

theorem lifted (fixed : Observation.Closed m) :
    let lifted := Constructor.machine p caller o (Observation.lift obs m)
    let plain := Constructor.machine p caller o m
    Tasks.Duration.Choice lifted test (Tasks.initial 10 x) ↔
      Tasks.Duration.Choice plain test (Tasks.initial 10 (Observation.node emptyObs x)) := by
  have agree := Observation.constructor p caller o (Observation.fixed (target := obs) fixed)
  exact (Tasks.Duration.start (i := 10) (q := x) agree).symm

theorem actualChoice (ok : Observation.accepts p = true) (room : a.next ≤ x.data.next) :
    let d := Workers.Frames.scheduled p pick minimum slice worker obs a
    let m := Constructor.machine p a.budget o d
    Tasks.Duration.Choice m test (Tasks.initial 10 x) := by
  apply (shifted room).mpr
  apply (lifted (closure ok {a with next := 0})).mpr
  simp only [reference,Interrupt.serviceAt,Interrupt.through]
  apply Tasks.Duration.supported (precise (fun _ => origins installed))
    (Tasks.Selection.Terminal.Search.start _ _)
  exact fun _ _ => supported (fun _ => origins installed)

#print axioms shifted
#print axioms lifted
#print axioms actualChoice
end Deadlines
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
