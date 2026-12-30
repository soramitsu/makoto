import HostTypedSharedTransport

/-! Bind publication to the actual handoff read from Core. A shallow
    entry cannot even reach the first constructor. The service proof
    applies after projecting the observation and allocation offset. -/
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

variable {tape : Machine.Tape obs} {f : Func}

theorem depth [Meaning] (source : echo bs = some p)
    (ok : Publication.checked p worker slice = true)
    (id : a.fid = 10) (args : a.args = []) (slot : p.fns[10]? = some f)
    (pos : 0 < a.budget.depth) (hit : Dispatch.read bs (actual a o tape) = .handoff x) :
    1 < a.budget.depth := by
  apply Classical.byContradiction
  intro tiny
  have shallow := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have test := (Bool.and_eq_true_iff.mp (Decision.required (Shallow.facts shallow).1).2.2).1
  have first := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp test).1).1).1
  have ready := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp first).1).2
  obtain ⟨_,_,h⟩ := Startup.inspected ready slot
  obtain ⟨_,_,init,gen⟩ := Startup.safe (obs := obs) h id args pos (.inl (by omega))
  have bad := (Rules.entry init (Transcript.checked source).1).mp gen o tape
  rw [hit] at bad
  exact bad

theorem project (read : Raw.decodeAll bs = some p) (accepted : Observation.accepts p = true)
    (hit : Dispatch.read bs (actual a o tape) = .handoff x) :
    let orig := Offset.origin (actual a o tape)
    Dispatch.start p (Observation.retape emptyObs orig) =
      .handoff (Observation.node emptyObs (Offset.drop a.next x)) := by
  simp only [Dispatch.read,EchoLock.decodeExact,read] at hit
  rw [Offset.enterAt] at hit
  dsimp only
  rw [Observation.enterAt emptyObs accepted]
  cases atZero : Dispatch.start p (Offset.origin (actual a o tape)) with
  | ordinary out =>
    rw [atZero] at hit
    cases out <;> contradiction
  | handoff w =>
    rw [atZero] at hit
    have eq : Offset.add a.next w = x := Dispatch.Result.handoff.inj hit
    rw [← eq,Offset.lower]
    rfl

theorem liftedSource (source : echo bs = some p) (words : ListenerFrames.check p = true)
    (accepted : Observation.accepts p = true) (ok : Publication.checked p worker slice = true)
    (id : a.fid = 10) (args : a.args = []) (deep : 1 < a.budget.depth)
    (room : a.next ≤ x.data.next) (hit : Dispatch.read bs (actual a o tape) = .handoff x) :
    let d := Workers.Frames.scheduled p pick minimum slice worker obs a
    Held (Constructor.machine p a.budget o d) x := by
  have mapped := project (Transcript.checked source).1 accepted hit
  apply (shifted room).mpr
  apply (lifted (closure accepted {a with next := 0})).mpr
  simp only [reference,Interrupt.serviceAt,Interrupt.through]
  exact handoff (req := Observation.retape emptyObs (Offset.origin (actual a o tape)))
    (service := Both.fromPolicy pick {a with next := 0}) (minimum := minimum)
    source words ok id args deep rfl mapped

#print axioms depth
#print axioms project
#print axioms liftedSource
end SharedFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
