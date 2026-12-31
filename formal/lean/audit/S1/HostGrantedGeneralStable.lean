import HostGrantedGeneralChain

/-! The entire listener suffix, on the actual interrupt-aware
    driver, uses the fresh counter and mutex from the chain endpoint.
    No schedule length or resource certificate is a hypothesis. -/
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


theorem owned (ready : Start p level minimum slice worker (parentAt v job body)) :
    Family.Frames (Counter.launch v job body) := by
  let a := parentAt v job body
  let t := Counter.launch v job body
  have only : Only t a := Offset.Alone.alone _
  have roster : Rounds.Roster t := by
    have bound : t.tasks.next = 2 := rfl
    refine ⟨by omega,only.2 0 (by decide),⟨a,only.1⟩,?_,?_⟩
    · intro i low high
      omega
    intro i high
    exact only.2 i (by omega)
  apply Family.frames roster
  intro i tag q slot
  by_cases main : i = 1
  · subst i
    cases slot.symm.trans only.1
    obtain ⟨_,_,_,_,_,_,_,base,_,_,_,_,_,_,_,cursor⟩ := ready
    exact retained (.inl base.held) cursor
  rw [only.2 i main] at slot
  contradiction

theorem issuance : Family.Issues p real :=
  fun w => (Workers.Frames.birth (Joint.issued w)).2

theorem children : Family.Launched real := by
  intro a tag c k launch
  have yes := Wrappers.system (p := p) (service := service) (level := req.budget.depth)
    (minimum := minimum) (slice := slice) (worker := worker)
    (caller := req.budget) (o := req.oracle) a
  rw [launch] at yes
  exact yes

theorem active (words : ListenerFrames.check p = true)
    (workers : Wrappers.Exact real v)
    (path : Publication.Chain p worker model (freshTable v) 6 (Counter.launch v job body))
    (ready : Start p req.budget.depth minimum slice worker (parentAt v job body)) :
    Family.Stable real (Counter.launch v job body) := by
  have run : Tasks.Reachable real (Tasks.initial 10 v) (.running (Counter.launch v job body)) :=
    actual Joint.installed path
  refine Family.stable (owned ready) issuance children ?_
    (fun _ low => Family.resumedWorkers run workers low)
  intro s t q w tag prior before live fire after
  have same := (before.rows.active live).2.2.1 rfl
  subst tag
  exact Start.kept words run rfl ready (.step prior (.schedule live fire)) after

theorem Open.noExit (words : ListenerFrames.check p = true)
    (h : Open p req service minimum slice worker v) :
    ¬ Tasks.Reachable real (Tasks.initial 10 v) (.exit z) := by
  obtain ⟨job,body,path,ready⟩ := h
  have run : Tasks.Reachable real (Tasks.initial 10 v) (.running (Counter.launch v job body)) :=
    actual Joint.installed path
  intro done
  exact Start.noExit words run rfl ready (forced Joint.installed path done)

#print axioms owned
#print axioms issuance
#print axioms children
#print axioms active
#print axioms Open.noExit

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
