import HostGrantedPublishPlan

/-! Off the interrupt site, service registration and continuation
    steps reach the same nodes in the ordinary task scheduler. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Mutex.Accept.Continuous
open Mutex.Accept
open Passage.Frontier.ListenerSteps
open Publication (reader readSetup)
variable {p : Schema.Program} {level minimum slice : Nat} {worker : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service req : HostBox.Request emptyObs}
    {r : Sample emptyObs} {x : Second emptyObs} {q : Decision.Plan} {addr : Int}
    {y : Trial emptyObs} {job : Constructor.Request} {bs : List UInt8}

namespace Passage.Frontier.ListenerSteps.Balance.Handles

namespace Metered

open Projected.Grant
open Raw.Full.SharedHeap.Schedule Raw.Full.SharedHeap.Schedule.Lifetime
namespace Automatic
variable {s t u : Mutex.Table} {a b c d e f : Mutex.Start}
    {n i : Nat} {h k : SharedHeap.State} {cs : List Sweep.Change}


local notation "actualDriver" => Interrupt.driver p level minimum slice worker m

theorem ordinary (off : Again.atPC a ≠ 72) (valid : m.dispatch a ≠ .fault .invalid) :
    (actualDriver).dispatch a = m.dispatch a := by
  have clear : Listener.Positive.park p (Listener.Configured.time level minimum slice a) a = none := by
    cases h : Listener.Positive.park p (Listener.Configured.time level minimum slice a) a with
    | none => rfl
    | some _ => exact (off (Interrupt.selected h).2.1).elim
  simp only [Interrupt.driver,Interrupt.action,clear,Option.isSome_none,Bool.false_eq_true,ite_false]
  rcases Signal.checked p worker m a with same | ⟨bad,_⟩
  · exact same
  exact False.elim (valid bad)

theorem create {cell : Tasks.Cell Raw.Full.Value} {next : Nat → Mutex.Start}
    (off : Again.atPC a ≠ 72) (go : m.dispatch a = .newCell cell next) :
    Edge actualDriver a (next i) i (i+1) := by
  have same : (actualDriver).dispatch a = .newCell cell next :=
    (ordinary off (by rw [go];intro h;cases h)).trans go
  intro s owned cells
  let t := {s.resume 1 10 (next i) with cells := s.cells.push cell}
  refine ⟨t,?_,⟨owned.1.resume _,owned.2⟩,congrArg (· + 1) cells⟩
  simp only [Family.PublicationCheck.forced,owned.1.1,same,cells]
  rfl

theorem resume (off : Again.atPC a ≠ 72) (go : m.dispatch a = .next b) :
    Edge actualDriver a b i i := by
  have same : (actualDriver).dispatch a = .next b :=
    (ordinary off (by rw [go];intro h;cases h)).trans go
  intro s owned cells
  refine ⟨s.resume 1 10 b,?_,⟨owned.1.resume _,owned.2⟩,cells⟩
  simp only [Family.PublicationCheck.forced,owned.1.1,same]
  rfl

#print axioms ordinary
#print axioms create
#print axioms resume
end Automatic

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
