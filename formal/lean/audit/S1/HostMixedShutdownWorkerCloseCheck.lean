import HostMixedShutdownWorkerCloseReturn

/-! Reconstruct the executable terminal certificate from the actual
    worker state, including the full code suffix and parent identity. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

namespace Walk
variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}
    {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {c d e : Config} {m u v : Mem} {n r : Nat}


namespace Finish
open EchoStart (cursor)
variable {tick : Nat}


theorem certificate {a : Continuous.Counter}
    (ok : Terminal.Ready p b a g body.code loc y)
    (paid : a.after.ticks = a.before.ctrl.ticks+1)
    (done : (Terminal.ending p b a g body.code (decide (y ≠ 0)).toNat).isSome = true) :
    Terminal.check p b y a = true := by
  have frame : Terminal.frame p b a g y = true := by
    simp only [Terminal.frame,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,
      decide_eq_true_eq,Option.isNone_iff_eq_none]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ok.accepts,ok.caller.active⟩,ok.caller.views⟩,ok.caller.types⟩,
      ok.layout⟩,paid⟩,ok.room⟩,ok.held⟩,ok.left⟩,ok.right⟩,ok.alignedAt⟩,ok.shape⟩
  have slots : Terminal.slots a y = true := by
    simp only [Terminal.slots,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
      List.isEmpty_iff,Bool.not_eq_true']
    refine ⟨⟨⟨⟨ok.parentAt,ok.capacity⟩,?_⟩,ok.back⟩,?_⟩
    · intro v mem
      obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
      exact ok.free i v hit
    simpa using ok.waiting
  simp only [Terminal.check,Option.any_eq_true,Bool.and_eq_true]
  refine ⟨g,ok.caller.fn,⟨frame,slots⟩,body.code,?_,?_,done⟩
  · rw [ok.live]
    rfl
  rw [ok.suffix]
  rfl

#print axioms certificate
end Finish
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
