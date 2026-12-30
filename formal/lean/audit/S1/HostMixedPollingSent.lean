import HostMixedPollingInitial

/-! At every reached socket, the five-tick send succeeds and
    either fork response takes the four-tick return path. -/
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

variable {s₀ : Mutex.Table}

theorem supports.checked (ok : supports p = true) : Listener.Configured.Reply.checked p = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1).1).1

theorem supports.size (ok : supports p = true) (layout : Layout p f body z) :
    43 < f.locals.length := by
  simp only [supports,layout.fn,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.2

theorem Arrived.sent (arrived : Arrived p f body l fd cap w (answer v fd))
    (layout : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (src : Script p f l mark) (ops : Tail f l hi lo)
    (ok : supports p = true) (space : 0 < worker.steps ∧ 1 < worker.depth)
    (wide : 14 ≤ slice) (root : Stable p f body l fd cap level minimum slice a)
    (chain : Response.Retry p level minimum slice t a n s₀ v)
    (hit : Response.attempt p level minimum slice v = some (false,w,answer v fd)) :
    Blank (store w) ∧ ∃ child, send p ⟨w.ctrl.ticks+5,level⟩ worker w =
      some (offeredAt w body l,child) := by
  have free := (stableAlong root loop src ops wide chain _ _ _ hit).1
  exact ⟨free,(arrived.snapshot src ops).send layout loop ops (Bool.and_eq_true_iff.mp ok).1
    space (free 35 (by decide) (by decide)) (Nat.le_refl _)⟩

theorem Arrived.successors (arrived : Arrived p f body l fd cap w (answer v fd))
    (layout : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (src : Script p f l mark) (ops : Tail f l hi lo)
    (ok : supports p = true) (space : 0 < worker.steps ∧ 1 < worker.depth)
    (wide : 14 ≤ slice) (root : Stable p f body l fd cap level minimum slice a)
    (one : Only t a) (fresh : t.tasks.next ≠ 1)
    (chain : Response.Retry p level minimum slice t a n s₀ v)
    (hit : Response.attempt p level minimum slice v = some (false,w,answer v fd)) :
    let u := offeredAt w body l
    let s := s₀.resume 1 10 w
    let m := FirstPair.machineAt p level minimum slice worker base b o
    let returned := fun j => Listener.Configured.Reply.Resumed p
      (time level minimum slice (Mutex.Accept.back u j)) u j
    ∃ child no yes, send p ⟨w.ctrl.ticks+5,level⟩ worker w = some (u,child) ∧
      returned none no ∧ returned (some s.tasks.next) yes ∧
      (Response.branches p level minimum slice worker
        (OptionStep.returning p level minimum slice worker base) m s w ↔
        FirstPair.successors m s u child no yes) := by
  intro u s m returned
  obtain ⟨_,child,ran⟩ := arrived.sent layout loop src ops ok space wide root chain hit
  have ret := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1).1
  obtain ⟨no,yes,refuse,grant,iff⟩ := arrived.offered (base := base) (b := b)
    (o := o) (minimum := minimum) layout loop ret (by omega : 4 ≤ slice) ran
    (OptionStep.returning p level minimum slice worker base) s
  obtain ⟨solo,index⟩ := chain.jobs one
  have new : s.tasks.next ≠ 1 := by change s₀.tasks.next ≠ 1; rw [index]; exact fresh
  exact ⟨child,no,yes,ran,refuse,grant,
    (Response.splitOffer (solo.resume w) new (by omega : 5 ≤ slice)).trans iff⟩

#print axioms supports.checked
#print axioms supports.size
#print axioms Arrived.sent
#print axioms Arrived.successors
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
