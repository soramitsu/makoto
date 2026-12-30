import HostGrantedGeneralSegment

/-! Align the independently checked publication changes with the
    chain from the original instructions. This connects the ledger
    to every running cut, during publication. -/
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
variable {s t u : Mutex.Table} {n : Nat} {z : Raw.Full.Value} {body : Raw.Block}

local notation "model" => Publication.model p req service req.budget.depth minimum slice worker
local notation "real" => Workers.Frames.system p service req.budget.depth minimum slice worker req.budget req.oracle



theorem meet {d : Mutex.Machine} {h : SharedHeap.State}
    (law : Signal.Origins p worker d)
    (path : Family.Segment (Interrupt.driver p level minimum slice worker d) o n s h t)
    (chain : Publication.Chain p worker d s n u) : t = u := by
  induction path generalizing u with
  | done => cases chain; rfl
  | move _ only _ _ ih =>
    cases chain with
    | more head tail =>
      cases only.2.1 _ (forward law head)
      exact ih tail

def CoverageAt (m : Mutex.Machine) (o : Heap.Oracle) (v : Mutex.Start) :=
  (∀ z, ¬ Tasks.Reachable m (Tasks.initial 10 v) (.exit z)) ∧
  (∀ t, Tasks.Reachable m (Tasks.initial 10 v) (.running t) → Family.BalanceAt m o v t) ∧
  ∃ s, Family.setup m v = some s ∧
    ∀ t, Tasks.Reachable m (.running s) (.running t) → Family.RecordedAt m o v t

theorem Open.account (words : ListenerFrames.check p = true)
    (workers : Wrappers.Exact real v)
    (gate : admitted p req service v = true)
    (trace : Family.PublicationCheck.check real v = some s)
    (h : Open p req service minimum slice worker v) :
    CoverageAt real (answers req service v) v := by
  have denied := fun z => h.noExit (z := z) words
  obtain ⟨job,body,path,ready⟩ := h
  obtain ⟨hit,run⟩ := Family.PublicationCheck.checked trace (paid gate)
  have same := meet Joint.installed run path
  subst s
  have stable := active words workers path ready
  have each := Family.every hit (paid gate) stable
  refine ⟨denied,?_,_,hit,each⟩
  intro t steps
  rcases run.route (q := v) rfl .start steps with early | late
  · exact early
  exact Family.afterSetup (each t late)

#print axioms meet
#print axioms Open.account

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
