import HostGrantedListenerReturns

/-! A task return is an exit only for slot one. A surviving
    uncapped route cannot issue that action, and no earlier
    transition can bypass the unique publication prefix. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage.Frontier
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

namespace ListenerSteps
variable {b : Raw.Budget} {i tag now : Nat} {sp : Shutdown.Spans}
    {s t : Mutex.Table} {yes : Bool}

local notation "system" => PoolCounter.installed p service level minimum slice worker caller o

variable {act : Mutex.Act} {q : Mutex.Start} {x : Int}

namespace Balance.Handles
open Publication (reader model idle readSetup)
variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x₀ : Second emptyObs}
    {plan : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}
    {bs : List UInt8} {due : List Nat} {count : Nat} {flag : Bool}


local notation "real" => Workers.Frames.system p service level minimum slice worker caller o

theorem Watches.noExit {x : Raw.Full.Value} (h : Watches system t) :
    ¬ Tasks.Step real (.running t) (.exit x) := by
  obtain ⟨w,slot,routes⟩ := h
  intro go
  cases go with
  | @schedule _ i tag actor _ live fire =>
    generalize eq : (real).dispatch actor = op at fire
    cases fire with
    | exit entry =>
      change i = 1 at entry
      subst i
      cases live.symm.trans slot
      rw [(routes 1).action] at eq
      cases routes 1 with
      | localStep _ _ step _ | launch _ _ step _ | add _ _ step _ =>
        rw [step] at eq
        contradiction

theorem Start.noExit {x : Raw.Full.Value} (ok : ListenerFrames.check p = true)
    (prefixRun : Tasks.Reachable real (Tasks.initial 10 q) (.running s))
    (start : s.tasks.read 1 = some (.live 10 a))
    (ready : Start p level minimum slice worker a) :
    ¬ Tasks.Reachable real (.running s) (.exit x) := by
  have watches : Watches system s := ⟨a,start,fun n => ready.routes n⟩
  intro path
  cases path with
  | step prior last =>
    cases last with
    | schedule live fire =>
      exact (Watches.along ok prefixRun watches prior).noExit (.schedule live fire)

#print axioms Watches.noExit
#print axioms Start.noExit

end Balance.Handles
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup

namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}

open Coverage.Transcript.Startup
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Shutdown.Joint

variable {p : Schema.Program} {service : HostBox.Request emptyObs} {worker caller : Raw.Budget}
    {minimum slice level : Nat} {pick : Profiles.Policy}


open Passage.Frontier.ListenerSteps.Balance
variable {bs : List UInt8} {s : Mutex.Chain} {n : Nat} {x : Raw.Full.Value} {a : SharedHeap.State}

theorem Segment.exit (steps : Segment m o n r a t) (done : Tasks.Reachable m (.running r) (.exit x)) :
    Tasks.Reachable m (.running t) (.exit x) := by
  induction steps with
  | done => exact done
  | move _ step _ _ ih =>
    rcases Coverage.Transcript.Startup.front done with eq|⟨y,one,tail⟩
    · contradiction
    cases step.2.1 y one
    exact ih tail

theorem noExit (hit : startup bs pick minimum slice = some (p,s,r)) (both : Both o)
    (tape : Observation.accepts p = true) (words : ListenerFrames.check p = true)
    (ready : ListenerSeed p minimum slice r) :
    ¬ Tasks.Reachable (system p pick minimum slice o)
      (Tasks.initial 10 s.first.before) (.exit x) := by
  obtain ⟨_,frames,_,all⟩ := allGrants hit
  obtain ⟨a,one⟩ := frames.rows.parent
  have initial := mappedHandoff tape (all o both).2.1
  have agree := agreesRaw (pick := pick) (minimum := minimum) (slice := slice) (o := o) tape
  let shift := @Observation.node emptyObs emptyObs
  have start : (Tasks.Transport.pool shift r).tasks.read 1 = some (.live 10 (shift a)) :=
    Tasks.Transport.live.mpr ⟨_,one,rfl⟩
  intro path
  have segment := (openedSeed (extracted hit).2 both).2.1
  have replay : Tasks.Reachable (raw p pick minimum slice o)
      (.running (Tasks.Transport.pool shift r)) (.exit x) :=
    (Tasks.Transport.reached (src := .running r) agree).mpr ⟨_,segment.exit path,rfl⟩
  exact Handles.Start.noExit words initial start (ready a one) replay

theorem unbounded (hit : startup bs pick minimum slice = some (p,s,r)) (both : Both o)
    (tape : Observation.accepts p = true) (words : ListenerFrames.check p = true)
    (ready : ListenerSeed p minimum slice r) (test : Raw.Full.Value → Prop) (n : Nat) :
    ¬ Tasks.Bound.finishes (system p pick minimum slice o) test n
      (Tasks.initial 10 s.first.before) := by
  intro budget
  obtain ⟨_,done,_⟩ := Tasks.Bound.reaches budget
  exact noExit hit both tape words ready done

#print axioms Segment.exit
#print axioms noExit
#print axioms unbounded
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
