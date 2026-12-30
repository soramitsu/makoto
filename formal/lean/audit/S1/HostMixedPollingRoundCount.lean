import HostMixedPollingDeclineCount

/-! One recurrent launch on the installed resuming service.
    Both grant and refusal restore the header invariant at the
    new count. The old atomic word is supplied only at fire time. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (install eligible openAt receive send)
open EchoParent (SetupSpans testZero)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u : Mutex.Start} {t : Mutex.Table} {z : SetupSpans} {m : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}

namespace Polling
open Listener.Configured.Discovery (Lead stop one ordinary silentStep)
open Listener.Positive (steps)
variable {s : Store} {before after : Raw.Config Raw.Window} {i k : Nat}
    {ad : Raw.Advice} {tail : Raw.Spine Raw.Window} {first : Bool} {xs : List Nat}
open EchoParent (Spans onCode offCode doneCode retryCode acceptOp negative)
open EchoReceive (putOther bitLive bitFree numberLive numberFree)
variable {mark : Spans}
variable {arm1 arm2 inner : Raw.Block} {loc : Schema.Span} {value : Bool} {jSlot : Nat}


variable {hi lo : Schema.Span}
open Listener.Configured.Discovery (Path head)
open Relay.Entry.Suffix (seen)

variable {v w child : Mutex.Start} {status : Int} {base : Mutex.Machine}
open Listener.Configured (frame time)
open Worker.Joint.Single (cells)

variable {total : Nat} {rights : S1.Frame} {flag : Bool}

open Listener.Configured Listener.Configured.Reply
variable {d : Again.Increment} {lim cost budget : Raw.Budget} {prior : Int}

structure ReturnsAt (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop)
    (fd : Int) (cap total : Nat) (m : Mutex.Machine) (v child : Mutex.Start) : Prop where
  launch : m.dispatch v = .spawn 14 child (Mutex.Accept.back (offeredAt v body l))
  grant : ∀ id, ∃ w, m.dispatch (Mutex.Accept.back (offeredAt v body l) (some id)) = .next w ∧
    w.ctrl.ticks = v.ctrl.ticks+9 ∧ Next p f body l fd cap total w ∧ Spare w
  refusal : ∃ a, ∃ d : Again.Increment,
    m.dispatch (Mutex.Accept.back (offeredAt v body l) none) = .next a ∧
    m.dispatch a = .atomic 2 3 (EchoCounter.op .failed d.resume) ∧
    ∀ y, Raw.Data.inRange .U64 y = true →
      ∃ w, m.dispatch (d.resume 42 (EchoCounter.word y)) = .next w ∧
        w.ctrl.ticks = v.ctrl.ticks+13 ∧ Next p f body l fd cap total w ∧ Spare w

theorem WaitingFork.returnsAt (h : WaitingFork p f body l fd cap total v status)
    (layout : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (ops : Tail f l hi lo) (ok : production p = true) (closeOK : closing p = true)
    (spare : Spare v) (late : 38 ≤ v.ctrl.ticks)
    (space : 0 < worker.steps ∧ 1 < worker.depth) (wide : 5 ≤ slice)
    (level minimum : Nat) (base : Mutex.Machine) (caller : Raw.Budget) (o : Heap.Oracle) :
    let m := FirstPair.machineAt p level minimum slice worker base caller o
    ∃ child, Listener.Configured.send p (time level minimum slice v) worker v =
        some (offeredAt v body l,child) ∧
      ReturnsAt p f body l fd cap total m v child := by
  intro m
  have paid : v.ctrl.ticks+5 ≤ (time level minimum slice v).steps :=
    Nat.le_trans (Nat.add_le_add_left wide _) (Nat.le_max_right _ _)
  obtain ⟨child,hit⟩ := h.send layout loop ops ok space spare paid
  have ret := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have checked := (Bool.and_eq_true_iff.mp ret).1
  have read := h.source layout loop ret
  have enough : 4 ≤ slice := by omega
  refine ⟨child,hit,?_,?_,?_⟩
  · have step := Response.offer (p := p) (m := OptionStep.returning p level minimum slice worker base)
      (level := level) (minimum := minimum) (slice := slice) (worker := worker)
      (b := caller) (o := o) late (Listener.Configured.sent hit).copy
    rw [hit] at step
    exact step
  · intro id
    obtain ⟨w,step,res⟩ := Listener.Configured.Reply.scheduled hit checked read h.free enough
      (some id) level minimum base caller o
    exact ⟨w,step,res.paid,h.granted layout loop ret spare hit res⟩
  have dest : Refusal.slots f = true := by
    simp only [closing,layout.fn,Option.any_some,Bool.and_eq_true] at closeOK
    exact closeOK.2.2
  obtain ⟨a,d,step,res,charge,call,rejoin⟩ := Refusal.completed hit checked read h.free
    (h.inspect closeOK spare) dest enough level minimum base caller o
  refine ⟨a,d,step,charge,?_⟩
  intro y bound
  obtain ⟨w,back,last,elapsed,_⟩ := rejoin y bound
  exact ⟨w,back,elapsed,h.declined layout loop ret closeOK spare hit res call last bound⟩

#print axioms WaitingFork.returnsAt
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
