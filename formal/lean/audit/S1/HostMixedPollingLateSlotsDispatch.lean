import HostMixedPollingLateSlotsInitial
import HostMixedPollingTraceCount

/-! A live parent at an open count either retries at the same count
    or launches a worker. Both possible replies restore this invariant
    at the new count, including the slots reserved for shutdown. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (time send)
open EchoParent (SetupSpans Spans)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget}
    {a u v w child : Mutex.Start} {t s₀ : Mutex.Table} {z : SetupSpans}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}
    {mark : Spans} {hi lo : Schema.Span}

namespace Polling
variable {s : Store} {total : Nat} {status prior : Int} {flag : Bool}

open Listener.Configured.Reply
variable {out : Outcome}

structure Ready (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop)
    (fd : Int) (cap total : Nat) (v : Mutex.Start) : Prop
    extends Repeatable p f body l fd cap total v where
  slots : LateSlots f v

theorem Trace.ready (trace : Trace p level minimum slice worker t w u (answer v fd) out)
    (continued : Continued p f body l fd cap t w u out)
    (arrived : Arrived p f body l fd cap w (answer v fd))
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark) (ops : Tail f l hi lo)
    (closeOK : closing p = true) (wide : 14 ≤ slice)
    (root : Stable p f body l fd cap level minimum slice a)
    (prepared : LateSlots.Prepared p f body l fd cap level minimum slice a)
    {initial : Mutex.Table} (late : 38 ≤ a.ctrl.ticks)
    (chain : Response.Retry p level minimum slice initial a n s₀ v)
    (hit : Response.attempt p level minimum slice v = some (false,w,answer v fd)) :
    Ready p f body l fd cap 1 out.back ∧ Ready p f body l fd cap 1 out.yes := by
  obtain ⟨denial,grant⟩ :=
    trace.afterRetries continued arrived loop src ops closeOK wide root late chain hit
  obtain ⟨left,right⟩ :=
    trace.lateSlots (LateSlots.afterRetries prepared loop src ops wide chain _ _ _ hit).1
  exact ⟨⟨denial,left⟩,⟨grant,right⟩⟩

structure Restores (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop)
    (fd : Int) (cap total : Nat) (m : Mutex.Machine) (v child : Mutex.Start) : Prop where
  launch : m.dispatch v = .spawn 14 child (Mutex.Accept.back (offeredAt v body l))
  grant : ∀ id, ∃ w, m.dispatch (Mutex.Accept.back (offeredAt v body l) (some id)) = .next w ∧
    w.ctrl.ticks = v.ctrl.ticks+9 ∧ Ready p f body l fd cap total w
  refusal : ∃ a, ∃ d : Again.Increment,
    m.dispatch (Mutex.Accept.back (offeredAt v body l) none) = .next a ∧
    m.dispatch a = .atomic 2 3 (EchoCounter.op .failed d.resume) ∧
    ∀ y, Raw.Data.inRange .U64 y = true →
      ∃ w, m.dispatch (d.resume 42 (EchoCounter.word y)) = .next w ∧
        w.ctrl.ticks = v.ctrl.ticks+13 ∧ Ready p f body l fd cap total w

theorem WaitingFork.restores (h : WaitingFork p f body l fd cap total v status)
    (layout : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (ops : Tail f l hi lo) (ok : production p = true) (closeOK : closing p = true)
    (spare : Spare v) (fresh : LateSlots f v) (late : 38 ≤ v.ctrl.ticks)
    (space : 0 < worker.steps ∧ 1 < worker.depth) (wide : 5 ≤ slice)
    (level minimum : Nat) (base : Mutex.Machine) (caller : Raw.Budget) (o : Heap.Oracle) :
    let m := FirstPair.machineAt p level minimum slice worker base caller o
    ∃ child, Restores p f body l fd cap total m v child := by
  intro m
  obtain ⟨child,hit,prior⟩ :=
    h.returnsAt layout loop ops ok closeOK spare late space wide level minimum base caller o
  have ret := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have checked := (Bool.and_eq_true_iff.mp ret).1
  have read := h.source layout loop ret
  have enough : 4 ≤ slice := by omega
  have elapsed := (Listener.Configured.sent hit).elapsed
  refine ⟨child,prior.launch,?_,?_⟩
  · intro id
    obtain ⟨w,step,res⟩ := Listener.Configured.Reply.scheduled hit checked read h.free enough
      (some id) level minimum base caller o
    obtain ⟨next,free⟩ := h.granted layout loop ret spare hit res
    have paid := res.paid
    exact ⟨w,step,by omega,⟨next,free,by omega⟩,fresh.granted hit res⟩
  have dest : Refusal.slots f = true := by
    simp only [closing,layout.fn,Option.any_some,Bool.and_eq_true] at closeOK
    exact closeOK.2.2
  obtain ⟨a,d,step,res,charge,call,rejoin⟩ := Refusal.completed hit checked read h.free
    (h.inspect closeOK spare) dest enough level minimum base caller o
  refine ⟨a,d,step,charge,?_⟩
  intro y bound
  obtain ⟨w,back,last,time,_⟩ := rejoin y bound
  obtain ⟨next,free⟩ := h.declined layout loop ret closeOK spare hit res call last bound
  exact ⟨w,back,time,⟨next,free,by omega⟩,fresh.declined hit res call last⟩

theorem Ready.round (h : Ready p f body l fd cap total v)
    (layout : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (src : Script p f l mark) (ops : Tail f l hi lo)
    (ok : production p = true) (closeOK : closing p = true)
    (openCap : cap = 0 ∨ total < cap)
    (space : 0 < worker.steps ∧ 1 < worker.depth) (wide : 14 ≤ slice)
    (level minimum : Nat) (base : Mutex.Machine) (caller : Raw.Budget) (o : Heap.Oracle) :
    let m := FirstPair.machineAt p level minimum slice worker base caller o
    ∃ w, m.dispatch v = .next w ∧ w.aux = v.aux ∧
      if answer v fd < 0 then
        w.ctrl.ticks = v.ctrl.ticks+errorCost cap ∧ Ready p f body l fd cap total w
      else
        w.ctrl.ticks = v.ctrl.ticks+socketCost cap ∧
        WaitingFork p f body l fd cap (EchoCounter.increment total) w (answer v fd) ∧
        ∃ child, Restores p f body l fd cap (EchoCounter.increment total) m w child := by
  intro m
  obtain ⟨flag,w,hit,held,result⟩ :=
    h.next.poll (level := level) (minimum := minimum) loop src ops openCap wide
  have fresh := h.next.retains loop src ops openCap h.free wide hit
  have slots := h.next.lateSlots loop src ops openCap h.slots wide hit
  have available := h.next.waiting (level := level) loop h.late
  have step := available.dispatch (m := OptionStep.returning p level minimum slice worker base)
    (worker := worker) (minimum := minimum) (slice := slice) (b := caller) (o := o)
  rw [hit] at step
  refine ⟨w,step,held,?_⟩
  cases flag with
  | true =>
    have failed := (Response.another (level := level) h.late hit).2
    rw [if_pos failed]
    simp only [if_true] at result
    have paid := h.late
    exact ⟨result.1,⟨result.2,fresh,by omega⟩,slots⟩
  | false =>
    obtain ⟨paid,_,pos⟩ := Response.socket h.late hit
    rw [if_neg (by omega : ¬ answer v fd < 0)]
    simp only [Bool.false_eq_true,if_false] at result
    exact ⟨result.1,result.2,result.2.restores layout loop ops ok closeOK fresh slots paid
      space (by omega : 5 ≤ slice) level minimum base caller o⟩

#print axioms Trace.ready
#print axioms WaitingFork.restores
#print axioms Ready.round
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
