import HostGrantedGeneralEntry
import HostTypedSharedSole

/-! Lift the source chain into the interrupt-aware scheduler. An
    ordinary published step cannot trigger a shutdown wake or be
    replaced by a worker return. -/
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

variable {s t u : Mutex.Table} {n : Nat} {z : Raw.Full.Value}

local notation "real" => Interrupt.driver p level minimum slice worker m

theorem forward (law : Signal.Origins p worker m)
    (head : Publication.Sole p worker m s (some t)) :
    Tasks.Step real (.running s) (.running t) := by
  obtain ⟨v,one,away,go⟩ := head
  have first := Signal.selected law (go false)
  have off : Listener.Positive.park p (Listener.Configured.time level minimum slice v) v = none := by
    cases h : Listener.Positive.park p (Listener.Configured.time level minimum slice v) v with
    | none => rfl
    | some _ => exact (away (Interrupt.selected h).2.1).elim
  apply Tasks.Step.schedule one.1
  simp only [Interrupt.driver,Interrupt.action,off,Option.isSome_none,Bool.false_eq_true,ite_false]
  rcases Signal.checked p worker m v with same | ⟨bad,_⟩
  · rw [show Signal.action p worker v (m.dispatch v) = m.dispatch v from same]
    exact Growth.transfer (m := m) rfl first
  rw [bad] at first
  cases first

theorem actual (law : Signal.Origins p worker m) (chain : Publication.Chain p worker m s n t) :
    Tasks.Reachable real (.running s) (.running t) := by
  induction chain with
  | done => exact .refl
  | more head _ ih =>
    exact Projected.Grant.Family.extend (.step .refl (forward law head)) ih

theorem forced (law : Signal.Origins p worker m) (chain : Publication.Chain p worker m s n t)
    (path : Tasks.Reachable real (.running s) (.exit z)) :
    Tasks.Reachable real (.running t) (.exit z) := by
  induction chain with
  | done => exact path
  | @more s t _ _ head _ ih =>
    rcases Coverage.Transcript.Startup.front path with eq|⟨y,one,tail⟩
    · contradiction
    cases y with
    | fault => cases Coverage.Transcript.Startup.front tail with
      | inl h => contradiction
      | inr h => obtain ⟨_,step,_⟩ := h; cases step
    | exit =>
      have next : Tasks.Step real (.running s) (.running t) := forward law head
      obtain ⟨v,alone,_,_⟩ := head
      have ended := alone.schedule.mp one
      have moved := alone.schedule.mp next
      generalize (real).dispatch v = op at ended moved
      cases ended
      cases moved with
      | finish h => exact False.elim (h rfl)
    | running =>
      obtain ⟨_,alone,away,go⟩ := head
      have eq := SharedFrames.chosen law go (SharedFrames.unparked alone away one)
      cases eq
      exact ih tail

#print axioms forward
#print axioms actual
#print axioms forced

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
