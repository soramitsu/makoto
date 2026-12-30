import HostMixedPollingHeaders

/-! Start polling from any verified PC 17 frame. The entry does
    not depend on how much call room the port reader retained. -/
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

theorem atControl (frame : Frame p f a) (live : Local p f (store a) fd cap)
    (slots : Blank (store a)) (site : a.ctrl = OptionStep.frame body 17 a.ctrl.ticks)
    (source : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (src : Script p f l mark) (ops : Tail f l hi lo) (wide : 19 ≤ slice) :
    let v := headerAt a body l a.ctrl.ticks cap
    let start := if cap = 0 then a else v
    Valid p f body l fd cap level minimum slice start ∧
      Stable p f body l fd cap level minimum slice start := by
  intro v
  have here : InLoop p f body l fd cap v :=
    ⟨a,_,_,true,frame,Empty.initial live source,rfl⟩
  have fresh : Blank (store v) := slots.header cap
  by_cases off : cap = 0
  · subst cap
    simp only [if_true]
    let b := time level minimum slice a
    have paid : v.ctrl.ticks+socketCost 0 ≤ b.steps :=
      Nat.le_trans (Nat.add_le_add_left wide _) (Nat.le_max_right _ _)
    have room : a.ctrl.ticks+6 ≤ b.steps := by
      have h : a.ctrl.ticks+19 ≤ b.steps :=
        Nat.le_trans (Nat.add_le_add_left wide _) (Nat.le_max_right _ _)
      omega
    have first := prefixAt frame live source site loop room
    have transfer : ∀ {flag w x}, (Listener.Configured.discover p b f 41 v).isSome = true →
        Listener.Configured.receive p b v = some (flag,w,x) →
        Listener.Configured.receive p b a = some (flag,w,x) := by
      intro flag w x short hit
      exact first.forward source.fn (atDecision frame live source site).reader
        (Nat.le_add_right _ 6) rfl (by decide : sites.length + 41 ≤ 48) short hit
    constructor
    · by_cases fail : answer v fd < 0
      · have due : v.ctrl.ticks+errorCost 0 ≤ b.steps := by
          apply Nat.le_trans _ paid
          exact Nat.add_le_add_left (by decide) _
        obtain ⟨w,hit,path,_,next⟩ := here.negative loop src fail due
        exact ⟨true,w,transfer (Option.isSome_iff_exists.mpr ⟨_,path⟩) hit,next⟩
      obtain ⟨w,hit,path,_,endState⟩ := here.positive loop src ops (Int.not_lt.mp fail) paid
      exact ⟨false,w,transfer (Option.isSome_iff_exists.mpr ⟨_,path⟩) hit,endState⟩
    obtain ⟨_,_,_,hit,short,after⟩ := here.preserved fresh loop src ops paid
    intro flag w x found
    cases Option.some.inj (found.symm.trans (transfer short hit))
    exact after
  simp only [if_neg off]
  exact ⟨here.read loop src ops (by omega),here.stable fresh loop src ops (by omega)⟩

#print axioms atControl
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
