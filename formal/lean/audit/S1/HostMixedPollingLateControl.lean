import HostMixedPollingControlEntry
import HostMixedPollingLateSlotsInitial

/-! Carry the shutdown destinations through the first read from
    either reader's verified PC 17 frame, including a zero limit. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Mutex.Accept
open Listener.Configured (time)
open EchoParent (SetupSpans Spans)
variable {p : Schema.Program} {f : Schema.Func} {minimum slice level cap : Nat}
    {a : Mutex.Start} {z : SetupSpans} {body : Raw.Block} {fd : Int}
    {l : Raw.Loop} {mark : Spans} {hi lo : Schema.Span}

theorem preparedControl (frame : Frame p f a) (live : Local p f (store a) fd cap)
    (slots : LateSlots f a) (site : a.ctrl = OptionStep.frame body 17 a.ctrl.ticks)
    (source : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (src : Script p f l mark) (ops : Tail f l hi lo) (wide : 19 ≤ slice) :
    let v := headerAt a body l a.ctrl.ticks cap
    LateSlots.Prepared p f body l fd cap level minimum slice (if cap = 0 then a else v) := by
  intro v
  have here : InLoop p f body l fd cap v :=
    ⟨a,_,_,true,frame,Empty.initial live source,rfl⟩
  have fresh : LateSlots f v := slots.seed
  split
  next off =>
    subst cap
    let b := time level minimum slice a
    have bound : a.ctrl.ticks+19 ≤ b.steps :=
      Nat.le_trans (Nat.add_le_add_left wide _) (Nat.le_max_right _ _)
    have paid : v.ctrl.ticks+socketCost 0 ≤ b.steps := bound
    have first := prefixAt frame live source site loop (by omega : a.ctrl.ticks+6 ≤ b.steps)
    obtain ⟨_,_,_,hit,short,after⟩ := LateSlots.advance here fresh loop src ops paid
    have read := first.forward source.fn (atDecision frame live source site).reader
      (Nat.le_add_right _ 6) rfl (by decide : sites.length + 41 ≤ 48) short hit
    intro flag w x found
    cases Option.some.inj (found.symm.trans read)
    exact after
  exact LateSlots.prepared here fresh loop src ops (by omega)

#print axioms preparedControl
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
