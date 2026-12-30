import HostGrantedBirthInitial

/-! Read the cap from the handoff. Both allocations occur before the
    original budget expires, so the renewal policy cannot change them. -/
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

local notation "input" => Observation.retape emptyObs (Entry.original grant)

def uncapped (p : Schema.Program) (v : Mutex.Start) :=
  decide (v.data.next = 0 ∧ v.ctrl.ticks + 6 < root.budget.steps) &&
    (readSetup p input v).any fun z => z.cap == 0

def Ready (p : Schema.Program) (service : HostBox.Request emptyObs) (minimum slice : Nat)
    (worker : Raw.Budget) (v : Mutex.Start) :=
  ∃ job body, Publication.Chain p worker (Publication.model p input service 3 minimum slice worker)
      (freshTable v) 6 (Counter.launch v job body) ∧
    Start p 3 minimum slice worker (parentAt v job body)

theorem fromHandoff {s : Mutex.Chain} (source : Transcript.echo bs = some p)
    (seen : Entry.inspect bs = some (p,s)) (ok : Publication.checked p worker slice = true)
    (enough : 19 ≤ slice) (depth : service.budget.depth = 3)
    (tape : Observation.accepts p = true)
    (early : uncapped p (Observation.node emptyObs s.first.before) = true) :
    Ready p service minimum slice worker (Observation.node emptyObs s.first.before) := by
  have hit : Dispatch.start p input = .handoff (Observation.node emptyObs s.first.before) := by
    rw [Observation.enterAt _ tape,Dispatch.splitEntry,((Entry.exercised seen).2 grant).1]
    rfl
  suffices cases : TracePrefix.Covers
      (fun u => uncapped p u = true → Ready p service minimum slice worker u)
      (Dispatch.start p input) by
    rw [hit] at cases
    exact cases early
  simp only [Publication.checked,Bool.and_eq_true] at ok
  apply TracePrefix.start source ok.1.1 rfl rfl (by decide)
  intro r x q addr cap ctx good y filled _ time _ gate
  obtain ⟨job,mk,proof⟩ := Publication.opening (level := 3) (minimum := minimum)
    (req := input) ctx ok.2 ok.1.2 rfl depth.symm good filled time
  have slots := Publication.readSlots (req := input) ctx ok.2 mk
  simp only [uncapped,slots,Bool.and_eq_true,decide_eq_true_eq,Option.any_some,beq_iff_eq] at gate
  obtain ⟨⟨cursor,paid⟩,rfl⟩ := gate
  have policy := proof.path
  have grants : Publication.granted input service (Publication.listener input r x q addr y) = true := by
    have first : (Publication.listener input r x q addr y).ctrl.ticks+1 < root.budget.steps := by omega
    have one : (Publication.listener input r x q addr y).ctrl.ticks+1 < (Observation.retape emptyObs (Entry.original grant)).budget.steps := first
    have two : (Publication.listener input r x q addr y).ctrl.ticks+6 < (Observation.retape emptyObs (Entry.original grant)).budget.steps := paid
    simp only [Publication.granted,Both.allows,if_pos two,if_pos one]
    rfl
  rw [if_pos grants] at policy
  exact ⟨_,_,policy,initial (req := input) ctx ok.2 ok.1.2 good filled mk enough cursor⟩

#print axioms fromHandoff
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
