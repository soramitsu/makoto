import HostMixedShutdownWorkerTerminalTime

/-! Checking the latest possible increment suffices for all shorter
    callbacks whose elapsed time fits in the counter's incoming clock. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Terminal
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

open WorkerTurn (Mem Config)
variable {p : Schema.Program} {b : Raw.Budget} {e : Continuous.Counter}
    {g : Func} {code : Raw.Block} {sp : Nat → Span} {old y : Int}
    {s : Store} {m : Mutex.Machine}

variable {offset : Nat} {a : Continuous.Counter}

theorem earlierFrame (paid : offset ≤ a.before.ctrl.ticks)
    (ok : frame p b a g y = true) :
    offset ≤ a.after.ticks ∧ frame p b (Early.atomic offset a) g y = true := by
  simp only [frame,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨yes,actor⟩,views⟩,decl⟩,layout⟩,tick⟩,room⟩,one⟩,left⟩,right⟩,align⟩,shape⟩ := ok
  refine ⟨by omega,⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨yes,actor⟩,views⟩,decl⟩,layout⟩,?_⟩,?_⟩,one⟩,left⟩,right⟩,align⟩,shape⟩⟩
  · simp only [Early.atomic,Early.start,Early.prior]
    omega
  simp only [Early.atomic,Early.prior]
  omega

theorem earlier (paid : offset ≤ a.before.ctrl.ticks)
    (ok : check p b y a = true) :
    check p b y (Early.atomic offset a) = true := by
  simp only [check,Option.any_eq_true,Bool.and_eq_true,Option.isSome_iff_exists] at ok ⊢
  obtain ⟨g,idx,⟨valid,held⟩,code,atCode,span,z,done⟩ := ok
  obtain ⟨enough,frameAt⟩ := earlierFrame paid valid
  exact ⟨g,idx,⟨frameAt,held⟩,code,atCode,span,_,earlierEnding enough done⟩

#print axioms earlierFrame
#print axioms earlier

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Terminal
