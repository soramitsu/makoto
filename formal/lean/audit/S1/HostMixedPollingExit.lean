import HostMixedPollingLeave

/-! The seven-tick exit is independent of the last launch reply.
    Keep that reply in the actual frame while replaying the
    ordinary control and store updates up to the close call. -/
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
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u v w : Mutex.Start} {t s₀ : Mutex.Table} {z : SetupSpans} {base : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop} {cap : Nat}
    {mark : Spans} {hi lo : Schema.Span}

namespace Polling
open EchoParent (onCode doneCode)
open EchoReceive (bitLive)
variable {s : Store} {total : Nat} {tail : Raw.Spine Raw.Window} {xs : List Nat}

open Listener.Positive (steps exitSites)

theorem carrySilent (hit : steps b p f xs v = some w) (rights : S1.Frame) :
    steps b p f xs (carry v rights) = some (carry w rights) := by
  induction xs generalizing v with
  | nil =>
    cases hit
    rfl
  | cons i xs ih =>
    rw [Listener.Positive.steps] at hit ⊢
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.not_eq_true'] at hit ⊢
    obtain ⟨token,quiet,q,step,rest⟩ := hit
    exact ⟨token,quiet,_,carryStep step rights,ih rest⟩

def stopping (v : Mutex.Start) (body : Raw.Block) (cap : Nat) :=
  Mutex.movedTo v (cursor body 22 [] (v.ctrl.ticks+7)) (Count.done (store v) cap)

theorem Next.leave (h : Next p f body l fd cap total v) (loop : Raw.Retry.listener body = some l)
    (src : Script p f l mark) (met : 0 < cap ∧ cap ≤ total) (paid : v.ctrl.ticks+7 ≤ b.steps) :
    steps b p f exitSites v = some (stopping v body cap) := by
  have openSite : sharedCopy (Mutex.movedTo (fixedAt v)
      (cursor l.body 0 (spine body l) (v.ctrl.ticks+1)) (store v)) = false := by
    obtain ⟨loc,site⟩ := src.test
    simp only [sharedCopy,Mutex.movedTo,cursor,Raw.machine,Raw.advance,site]
    rfl
  have begin := (beginSteps (a := fixedAt v) h.base h.live.toLocal loop
    (by omega : v.ctrl.ticks < b.steps) false openSite).2 [33,34,35,36,0,38,39]
  have hit := begin.trans (Count.leave h.base h.live src met
    (by omega : v.ctrl.ticks+1+6 ≤ b.steps))
  change steps b p f exitSites (enterAt (fixedAt v) body l false v.ctrl.ticks (store v)) =
    some (stopping (fixedAt v) body cap) at hit
  rw [h.enter] at hit
  exact carrySilent hit v.aux

#print axioms carrySilent
#print axioms Next.leave
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
