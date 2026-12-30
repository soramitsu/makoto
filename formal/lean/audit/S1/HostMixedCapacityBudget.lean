import HostMixedCapacityUniform
import HostTaskVariableSendClock

/-! At equal depth, sufficient renewable budgets give
    exactly the same read and fork obligations. The final driver
    and its fallback are parameters and are never replaced. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (install eligible openAt receive send)
open EchoParent (SetupSpans testZero)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u : Mutex.Start} {t : Mutex.Table} {z : SetupSpans} {m : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}

namespace Response
open Listener.Configured (time received)
variable {v w c : Mutex.Start} {flag : Bool} {status : Int} {d : Mutex.Machine}
    {s : Mutex.Table} {i : Nat}

open Listener.Configured.Discovery (sendFull)

theorem forkAt (wide : 5 ≤ slice) :
    branches p level minimum slice worker m d s v ↔
      match send p ⟨v.ctrl.ticks+5,level⟩ worker v with
      | some (w,c) =>
        Offset.Alone.Safe d (.running (Tasks.Selection.fork s 1 10 14 c (Mutex.Accept.back w) false)) ∧
        Offset.Alone.Safe d (.running (Tasks.Selection.fork s 1 10 14 c (Mutex.Accept.back w) true))
      | none => Enabled d s (m.dispatch v) := by
  unfold branches
  dsimp only
  rw [← sendFull _ _ _ _ minimum slice wide]
  cases hit : send p (time level minimum slice v) worker v with
  | none => rfl
  | some pair =>
    obtain ⟨w,c⟩ := pair
    exact and_iff_right (Listener.Configured.sent hit)

theorem sameFork {floor steps : Nat} (wide : 5 ≤ slice) (paid : 5 ≤ steps) :
    branches p level minimum slice worker m d s v ↔ branches p level floor steps worker m d s v :=
  (forkAt wide).trans (forkAt paid).symm

theorem sameEnds {floor steps : Nat} (wide : 48 ≤ slice) (paid : 48 ≤ steps) :
    Ends p level minimum slice worker m d t a ↔ Ends p level floor steps worker m d t a := by
  rw [uniform wide,uniform paid]
  refine forall_congr' fun n => forall_congr' fun s => forall_congr' fun v =>
    forall_congr' fun _ => and_congr Iff.rfl ?_
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => sameFork (by omega) (by omega)

#print axioms forkAt
#print axioms sameFork
#print axioms sameEnds
end Response
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
