import HostMixedRuntime
import HostCellEntryRouted

/-! Remove incomplete or unsuccessful listen attempts. Vary the
    resource counters independently and preserve every admissible tape
    agreeing on the captured requests, including its unused suffix. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192


namespace Startup
open HostReserve.VC.Package.Echo.Parent (root emptyObs inputsAt)
open Mutex.Accept.Choices (Forced)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {drivers : Drivers}

open Entry.Transcript (Report listen agrees turns trial adjust)

def input (i n m : Nat) : HostReserve.VC.Input :=
  {root with budget := {root.budget with steps := m},fuel := n,next := i}

inductive Before (bs : List UInt8) (p : Schema.Program) :
    ∀ (obs : Machine.Obs), HostReserve.VC.Input → Machine.Tape obs → Prop where
  | captured {fd : Int} {r : Report emptyObs} {tape : Machine.Tape emptyObs}
      (i n m : Nat) (read : listen bs fd = some (p,r)) (same : agrees tape r.log)
      (early : fd < 0 ∨ n < turns fd ∨ m < Entry.Transcript.allowance fd) :
      Before bs p emptyObs (input i n m) tape

theorem returned {obs : Machine.Obs} {a : HostReserve.VC.Input} {tape : Machine.Tape obs}
    (early : Before bs p obs a tape) (o : Heap.Oracle) (driver : Driver obs) :
    let req := actual a o tape
    Runtime p req driver (Dispatch.read bs req) := by
  cases early with
  | @captured fd r tape i n m read same short =>
    obtain ⟨f,c,t,boot,result⟩ := Dispatch.routed read tape same o i n m
    let req := recap (adjust (trial fd) tape o i n) m
    change Runtime p req driver (Dispatch.read bs req)
    dsimp only at result
    split at result
    · rename_i enough
      have refused : fd < 0 := by omega
      rw [if_pos refused] at result
      obtain ⟨_,done,_⟩ := result
      unfold req
      rw [done]
      trivial
    · obtain ⟨_,_,done⟩ := result
      unfold req
      rw [done]
      rfl

#print axioms returned
end Startup
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
