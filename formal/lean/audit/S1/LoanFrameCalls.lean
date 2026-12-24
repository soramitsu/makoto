import LoanTraceSound

/-! Outside the primitive destination set, every successful instruction
preserves each caller local. This result does not assume a successful
remainder, a typed witness for the initial slot, or a terminal answer. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Footprint
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

def writes (i : Nat) : Loop.Op → Bool
  | .copy j _ | .zero16 j | .positive j _ | .increment j _ => i == j
  | .dispatch => i == 1
  | .step => i == 1 || i == 5

def Clear (i : Nat) (ops : List Loop.Op) := ∀ k ∈ ops, writes i k = false

variable {s t saved entry out : Frame} {v : Value} {i : Nat} {q : Mixed.Plan}
  {p : Schema.Program} {o : Sequence.Orders} {k : Loop.Op}

theorem send_keeps (stage : send s q = some (saved,entry)) (away : i ≠ 1)
    (retained : q.moved i = false) : saved i = s i := by
  obtain ⟨⟨u,a⟩,prepared,last⟩ := Option.bind_eq_some_iff.mp stage
  cases last
  have kept : suspend u i = u i := slot_frame _ _ away
  exact kept.trans (by simpa [retained] using Mixed.consumed prepared i)

theorem finish_keeps (done : Mixed.finish q saved out v = some t)
    (loan : protectedSlot q.loans i) (dest : q.dst ≠ some i) : t i = saved i := by
  obtain ⟨u,writes,rfl⟩ := Mixed.finished done
  have restored := restore_frame writes loan
  cases h : q.dst with
  | none => simpa [Mixed.result,h] using restored
  | some j =>
    have neq : i ≠ j := by rintro rfl; contradiction
    simpa [Mixed.result,h,setSlot,neq] using restored

theorem dispatch_keeps (stage : send s dispatch = some (saved,entry))
    (done : Mixed.finish dispatch saved out v = some t) (away : i ≠ 1) : t i = s i := by
  have loan : protectedSlot dispatch.loans i := by
    intro l mem _
    simp only [dispatch,List.mem_singleton] at mem
    subst l; exact away
  exact (finish_keeps done loan (by simp [dispatch])).trans (send_keeps stage away rfl)

theorem step_keeps (stage : send s {loopCall with dst := none} = some (saved,entry))
    (done : Mixed.finish loopCall saved out v = some t) (away : i ≠ 1) (dest : i ≠ 5) : t i = s i := by
  have loan : protectedSlot loopCall.loans i := by
    intro l mem _
    simp only [loopCall,List.mem_singleton] at mem
    subst l; exact away
  have outSlot : loopCall.dst ≠ some i := fun h => dest (Option.some.inj h.symm)
  exact (finish_keeps done loan outSlot).trans (send_keeps stage away rfl)

theorem scalar (notStep : k ≠ .step) (notDispatch : k ≠ .dispatch)
    (clear : writes i k = false) (ok : Loop.applyOp p o s k = some t) :
    t i = s i := by
  cases k with
  | step | dispatch => contradiction
  | zero16 j =>
    cases ok
    exact slot_frame _ _ (by simpa [writes] using clear)
  | copy j a =>
    cases read : s a with
    | none => simp [Loop.applyOp,read] at ok
    | some value =>
      cases value <;> simp [Loop.applyOp,read] at ok
      subst t
      exact slot_frame _ _ (by simpa [writes] using clear)
  | positive j a | increment j a =>
    simp only [Loop.applyOp] at ok
    split at ok <;> try contradiction
    all_goals
      first | cases ok | (obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp ok; cases last)
      exact slot_frame _ _ (by simpa [writes] using clear)

theorem ordinary (link : Structured.Interface p) (clear : writes i k = false)
    (ok : Structured.invoke p o s k = some t) : t i = s i := by
  cases k with
  | dispatch =>
    simp only [Structured.invoke,link.1,link.2,bind,Option.bind_some,dispatchSuspended] at ok
    obtain ⟨⟨_,_⟩,stage,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp h
    exact dispatch_keeps stage done (by simpa [writes] using clear)
  | step =>
    simp only [Structured.invoke,link.1,link.2,bind,Option.bind_some] at ok
    obtain ⟨⟨_,_⟩,stage,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp h
    simp [writes] at clear
    exact step_keeps stage done clear.1 clear.2
  | copy | zero16 | increment | positive =>
    exact scalar (p := p) (o := o) (by simp) (by simp) clear ok

theorem traced {a b : Traced.State} (link : Structured.Interface p) (clear : writes i k = false)
    (ok : Traced.perform p o a k = some b) : b.frame i = a.frame i := by
  cases k with
  | dispatch =>
    obtain ⟨r,called,rfl⟩ := Option.map_eq_some_iff.mp ok
    change Traced.exitCall p o a.frame = some r at called
    simp only [Traced.exitCall,link.1,link.2,bind,Option.bind_some,Traced.fire] at called
    obtain ⟨⟨_,_⟩,stage,h⟩ := Option.bind_eq_some_iff.mp called
    obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,done,last⟩ := Option.bind_eq_some_iff.mp h
    cases last
    exact dispatch_keeps stage done (by simpa [writes] using clear)
  | step =>
    obtain ⟨r,called,rfl⟩ := Option.map_eq_some_iff.mp ok
    change Traced.stepCall p o a.frame = some r at called
    simp only [Traced.stepCall,link.1,link.2,bind,Option.bind_some] at called
    obtain ⟨⟨_,_⟩,stage,h⟩ := Option.bind_eq_some_iff.mp called
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,done,last⟩ := Option.bind_eq_some_iff.mp h
    cases last
    simp [writes] at clear
    exact step_keeps stage done clear.1 clear.2
  | copy | zero16 | increment | positive =>
    simp only [Traced.perform,Option.map_eq_some_iff] at ok
    obtain ⟨_,ran,rfl⟩ := ok
    exact scalar (by simp) (by simp) clear ran

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Footprint
