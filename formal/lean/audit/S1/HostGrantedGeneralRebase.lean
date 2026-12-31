import HostGrantedGeneralAccount
import HostGrantedBirthService

/-! Normalize a handoff, preserving the caller's oracle offset.
    Compare the concrete and normalized schedulers through the same
    driver that is used in the package theorem. -/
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

open Projected.Grant Tasks.Transport
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Offset
variable {obs : Machine.Obs} {a : HostBox.Request obs} {w : Node obs}
    {pick : Profiles.Policy}


def inputOf (a : HostBox.Request obs) : HostReserve.VC.Input :=
  ⟨a.fid,a.args,a.budget,a.fuel,a.next,a.world,a.input⟩

def relativeRequest (a : HostBox.Request obs) :=
  Observation.retape emptyObs (Offset.origin a)

def renew (pick : Profiles.Policy) (a : HostBox.Request obs) :=
  Counter.Both.fromPolicy pick {inputOf a with next := 0}

def initialOf (a : HostBox.Request obs) (w : Node obs) :=
  Observation.node emptyObs (Offset.drop a.next w)

theorem rebase (source : Transcript.echo bs = some p)
    (ok : Observation.accepts p = true)
    (hit : Dispatch.read bs a = .handoff w) :
    Offset.add a.next (Offset.drop a.next w) = w ∧
    Dispatch.start p (relativeRequest a) = .handoff (initialOf a w) := by
  simp only [Dispatch.read,EchoLock.decodeExact,(Transcript.checked source).1] at hit
  rw [Offset.enterAt] at hit
  cases h : Dispatch.start p (Offset.origin a) with
  | ordinary out => rw [h] at hit; cases out <;> contradiction
  | handoff q =>
    rw [h] at hit
    change Dispatch.Result.handoff (Offset.add a.next q) = .handoff w at hit
    cases hit
    simp only [initialOf,relativeRequest,Offset.lower,Observation.enterAt emptyObs ok,h]
    exact ⟨True.intro,rfl⟩

def current (p : Schema.Program) (pick : Profiles.Policy)
    (minimum slice : Nat) (worker : Raw.Budget) (a : HostBox.Request obs) :=
  Constructor.machine p a.budget a.oracle
    (Workers.Frames.scheduled p pick minimum slice worker obs (inputOf a))

def low (p : Schema.Program) (pick : Profiles.Policy)
    (minimum slice : Nat) (worker : Raw.Budget) (a : HostBox.Request obs) :=
  Constructor.machine p a.budget (relativeRequest a).oracle
    (Observation.lift obs (Frontier.reference p pick minimum slice worker {inputOf a with next := 0}))

def plain (p : Schema.Program) (pick : Profiles.Policy)
    (minimum slice : Nat) (worker : Raw.Budget) (a : HostBox.Request obs) :=
  Workers.Frames.system p (renew pick a) a.budget.depth minimum slice
    worker a.budget (relativeRequest a).oracle

theorem shifted : Agrees (Offset.add a.next) (low p pick minimum slice worker a)
    (current p pick minimum slice worker a) := by
  exact Offset.constructor p a.budget a.oracle
    (Offset.shifted a.next (Observation.lift obs
      (Frontier.reference p pick minimum slice worker {inputOf a with next := 0})))

theorem retaped (ok : Observation.accepts p = true) :
    Agrees (Observation.node emptyObs) (low p pick minimum slice worker a)
      (plain p pick minimum slice worker a) := by
  have related := Observation.constructor p a.budget (relativeRequest a).oracle
    (Observation.fixed (target := obs)
      (Frontier.closure (pick := pick) (minimum := minimum) (slice := slice)
        (worker := worker) ok {inputOf a with next := 0}))
  simp only [Frontier.reference,Interrupt.serviceAt,Interrupt.through] at related
  exact related

#print axioms rebase
#print axioms shifted
#print axioms retaped

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
