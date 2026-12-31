import HostGrantedListenerFire

/-! The selected worker may change either shared payload but it
    cannot replace the parent's row. The listener itself uses the
    typed current cell. Quantify over arbitrary finite histories. -/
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

def Watches (m : Mutex.Machine) (s : Mutex.Table) :=
  ∃ v, s.tasks.read 1 = some (.live 10 v) ∧ ∀ n, Route m n v

theorem Watches.advance (ok : ListenerFrames.check p = true)
    (prefixRun : Tasks.Reachable real (Tasks.initial 10 q) (.running s))
    (h : Watches system s) (go : Tasks.Step real (.running s) (.running t)) :
    Watches system t := by
  obtain ⟨cells,bound,_⟩ := ListenerFrames.scheduled ok prefixRun
  obtain ⟨v,live,routes⟩ := h
  cases go with
  | @schedule _ i tag actor _ hit fire =>
    by_cases chosen : 1 = i
    · subst i
      cases hit.symm.trans live
      obtain ⟨w,found,_⟩ := (routes 1).fired cells bound fire
      refine ⟨w,found,?_⟩
      intro n
      obtain ⟨_,seen,rest⟩ := (routes (n+1)).fired cells bound fire
      cases seen.symm.trans found
      exact rest
    exact ⟨v,fire.frame chosen bound live,routes⟩

theorem Watches.along (ok : ListenerFrames.check p = true)
    (prefixRun : Tasks.Reachable real (Tasks.initial 10 q) (.running s))
    (h : Watches system s) (path : Tasks.Reachable real (.running s) (.running t)) :
    Watches system t := by
  generalize eq : Tasks.State.running t = out at path
  induction path generalizing t with
  | refl => cases eq;exact h
  | step prior go ih =>
    cases eq
    cases go with
    | schedule live fire =>
      exact Watches.advance ok (Projected.Grant.Family.extend prefixRun prior)
        (ih rfl) (.schedule live fire)

theorem Start.kept (ok : ListenerFrames.check p = true)
    (prefixRun : Tasks.Reachable real (Tasks.initial 10 q) (.running s))
    (start : s.tasks.read 1 = some (.live 10 a))
    (ready : Start p level minimum slice worker a)
    (path : Tasks.Reachable real (.running s) (.running t))
    (hit : t.tasks.read 1 = some (.live 10 w)) : Retains w := by
  have watches : Watches system s := ⟨a,start,fun n => ready.routes n⟩
  obtain ⟨v,found,routes⟩ := Watches.along ok prefixRun watches path
  cases found.symm.trans hit
  exact (routes 1).current.1

#print axioms Watches.advance
#print axioms Watches.along
#print axioms Start.kept

end Balance.Handles
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
