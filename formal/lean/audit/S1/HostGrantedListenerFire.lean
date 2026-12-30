import HostGrantedListenerUncapped
import HostTypedParentDriver

/-! A service route below the park site is also the dispatched
    interrupt action. The actual old value of the counter chooses
    the continuation. Neither the launch decision nor scheduling
    order is restricted. -/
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

theorem Route.valid (before : Route m (n+1) v) : m.dispatch v ≠ .fault .invalid := by
  intro eq
  cases before with
  | localStep _ _ hit _ | launch _ _ hit _ | add _ _ hit _ => rw [hit] at eq;contradiction

theorem Route.action (before : Route system (n+1) v) :
    (real).dispatch v = (system).dispatch v := by
  have off : Listener.Positive.park p (time level minimum slice v) v = none := by
    cases seen : Listener.Positive.park p (time level minimum slice v) v with
    | none => rfl
    | some _ =>
      have pc := (Interrupt.selected seen).2.1
      have early := before.current.2
      omega
  simp only [Workers.Frames.system,Interrupt.driver,Interrupt.action,off,Option.isSome_none,
    Bool.false_eq_true,if_false]
  rcases Signal.checked p worker system v with same|⟨bad,_⟩
  · exact same
  exact (before.valid bad).elim

theorem Route.fired (before : Route system (n+1) v) (cells : ListenerFrames.Cells s)
    (bound : 1 < s.tasks.next)
    (fire : Tasks.Fire real s 1 10 ((real).dispatch v) (.running t)) :
    ∃ w, t.tasks.read 1 = some (.live 10 w) ∧ Route system n w := by
  rw [before.action] at fire
  cases before with
  | localStep _ _ hit suffix =>
    rw [hit] at fire
    cases fire
    exact ⟨_,rfl,suffix⟩
  | launch _ _ hit resume =>
    rw [hit] at fire
    cases fire with
    | spawnNo => exact ⟨_,rfl,resume none⟩
    | spawnYes =>
      refine ⟨_,?_,resume (some s.tasks.next)⟩
      simp [Tasks.Pool.resume,Tasks.Table.push,Tasks.Table.put,Nat.ne_of_lt bound]
  | add _ _ hit resume =>
    rw [hit] at fire
    cases fire with
    | atomic found =>
      rename_i old
      have typed : AtomicWords.typed .U64 old := (cells.2 _ _ found).2 rfl
      obtain ⟨x,rfl,range⟩ := typed
      exact ⟨_,rfl,resume x range⟩

#print axioms Route.valid
#print axioms Route.action
#print axioms Route.fired

end Balance.Handles
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
