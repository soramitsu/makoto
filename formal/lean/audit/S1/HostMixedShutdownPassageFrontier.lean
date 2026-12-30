import HostMixedShutdownPassagePublished
import HostMixedShutdownJointRestartReplay

/-! A finite prefix need not contain a successful accept. At the
    boundary we require only that the current cursor is not a park.
    A completed route inherits the original stronger proof. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage.Frontier
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
open Interrupt.Restart (First Front Reached)
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

inductive Prefix (p : Schema.Program) (m : Mutex.Machine) : Mutex.Start → Nat → Prop where
  | cutoff {v : Mutex.Start} (away : Again.atPC v ≠ 72) : Prefix p m v 0
  | route {n bound : Nat} {v : Mutex.Start} (h : RouteBound p m v bound) : Prefix p m v n
  | localStep {v w : Mutex.Start} {n : Nat} (away : Again.atPC v ≠ 72)
      (next : m.dispatch v = .next w) (later : Prefix p m w n) : Prefix p m v (n+1)
  | launch {v child : Mutex.Start} {back : Post.Task → Mutex.Start} {n : Nat}
      (away : Again.atPC v ≠ 72) (start : m.dispatch v = .spawn 14 child back)
      (resume : ∀ id, Prefix p m (back id) n) : Prefix p m v (n+1)
  | add {v : Mutex.Start} {n : Nat} {d : Again.Increment} (away : Again.atPC v ≠ 72)
      (charge : m.dispatch v = .atomic 2 3 (EchoCounter.op .failed d.resume))
      (resume : ∀ x, Raw.Data.inRange .U64 x = true →
        Prefix p m (d.resume 42 (EchoCounter.word x)) n) : Prefix p m v (n+1)

theorem Prefix.away (h : Prefix p m v n) : Again.atPC v ≠ 72 := by
  cases h with
  | route done =>
    cases done with
    | done _ ready _ => rw [Again.atPC,ready.ctrl];exact (by decide : 68 ≠ 72)
    | _ => assumption
  | _ => assumption

theorem Prefix.shrink {a b : Nat} (h : Prefix p m v a) (le : b ≤ a) : Prefix p m v b := by
  induction h generalizing b with
  | cutoff off => rw [Nat.eq_zero_of_le_zero le]; exact .cutoff off
  | route done => exact .route done
  | localStep off next _ ih =>
    cases b with
    | zero => exact .cutoff off
    | succ => exact .localStep off next (ih (by omega))
  | launch off start _ ih =>
    cases b with
    | zero => exact .cutoff off
    | succ => exact .launch off start (fun id => ih id (by omega))
  | add off charge _ ih =>
    cases b with
    | zero => exact .cutoff off
    | succ => exact .add off charge (fun x ok => ih x ok (by omega))

#print axioms Prefix.away
#print axioms Prefix.shrink
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
