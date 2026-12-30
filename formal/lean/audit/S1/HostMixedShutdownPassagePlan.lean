import HostMixedShutdownChoiceAt
import HostMixedShutdownDrainBudget

/-! The listener must eventually see enough accepted sockets to
    reach its positive cap. A refusal consumes a close reply before
    trying again, while a grant leaves that reply for the next accept.
    Check both possibilities on the supplied host tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

def enough (fd : Int) (cap : Nat) : Nat → Nat → Machine.Tape emptyObs → Bool
  | 0, total, _ => decide (0 < cap ∧ cap ≤ total)
  | n+1, total, rs =>
    if 0 < cap ∧ cap ≤ total then true
    else if EchoParent.status rs (EchoParent.acceptSite fd) < 0 then
      enough fd cap n total (Machine.tail rs)
    else
      enough fd cap n (EchoCounter.increment total) (Machine.tail rs) &&
      enough fd cap n (EchoCounter.increment total) (Machine.tail (Machine.tail rs))

/-- Only nonterminal listener instructions are counted. The last
    instruction reaches the verified wait loop at 68. -/
inductive RouteBound (p : Schema.Program) (m : Mutex.Machine) : Mutex.Start → Nat → Prop where
  | done {f : Func} {body : Raw.Block} {z : Shutdown.Spans} {v : Mutex.Start}
      {fd : Int} {cap total n : Nat}
      (src : Shutdown.Layout p f body z) (ready : Shutdown.Ready p f body z v fd cap total)
      (late : 38 ≤ v.ctrl.ticks) : RouteBound p m v n
  | localStep {v w : Mutex.Start} {n : Nat} (away : Again.atPC v ≠ 72) (next : m.dispatch v = .next w)
      (later : RouteBound p m w n) : RouteBound p m v (n+1)
  | launch {v child : Mutex.Start} {back : Post.Task → Mutex.Start} {n : Nat} (away : Again.atPC v ≠ 72)
      (start : m.dispatch v = .spawn 14 child back)
      (resume : ∀ id, RouteBound p m (back id) n) : RouteBound p m v (n+1)
  | add {v : Mutex.Start} {n : Nat} {d : Again.Increment} (away : Again.atPC v ≠ 72)
      (charge : m.dispatch v = .atomic 2 3 (EchoCounter.op .failed d.resume))
      (resume : ∀ x, Raw.Data.inRange .U64 x = true →
        RouteBound p m (d.resume 42 (EchoCounter.word x)) n) : RouteBound p m v (n+1)

theorem RouteBound.extend {a b : Nat} (h : RouteBound p m v a) (le : a ≤ b) :
    RouteBound p m v b := by
  induction h generalizing b with
  | done h ready late => exact .done h ready late
  | localStep away next _ ih =>
    cases b with
    | zero => omega
    | succ => exact .localStep away next (ih (by omega))
  | launch away start _ ih =>
    cases b with
    | zero => omega
    | succ => exact .launch away start (fun id => ih id (by omega))
  | add away charge _ ih =>
    cases b with
    | zero => omega
    | succ => exact .add away charge (fun x ok => ih x ok (by omega))

structure Source (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop)
    (worker : Raw.Budget) (slice : Nat) : Prop where
  shape : ∃ z, Capacity.Layout p f body z
  loop : Raw.Retry.listener body = some l
  read : ∃ mark, Script p f l mark
  operations : ∃ hi lo, Tail f l hi lo
  supported : production p = true
  close : closing p = true
  finish : Shutdown.Source.check p = true
  space : 0 < worker.steps ∧ 1 < worker.depth
  wide : 14 ≤ slice

theorem Source.header (h : Source p f body l worker slice)
    (parent : Polling.Ready p f body l fd cap total v) :
    Again.atPC v = 32 := by
  have site : l.site = 32 := by
    have loop := h.loop
    unfold Raw.Retry.listener at loop
    split at loop <;> cases loop
    rfl
  unfold Again.atPC
  rw [parent.next.ctrl]
  simp [loopAt,state,Raw.Full.place,site]

#print axioms RouteBound.extend
#print axioms Source.header
end Passage
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
