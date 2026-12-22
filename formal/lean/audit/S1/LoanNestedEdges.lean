import LoanNestedSteps

/-! In a live iteration the outer guard implies the inner guard.
The break arm selects exit 1, with a second dispatch. The other
arm resumes the outer loop directly. The published rank and
preservation obligations for these paths have different types. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Steps
open Sequence.Certificates.NestedReceipt
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

variable {n k i : Int}

def Advance (n k i : Int) := Header n (k-1) (i+1) ∧ 0 ≤ k ∧ k-1 < k

theorem on_break (establish : goal18) (rank : goal19) (p r : Input) (h : After n k i)
    (test : decide (n > 0) = true) (took : decide (k-1 > 0) = true) : Advance n k i := by
  have kept := establish n p.array p.write.array p.write.array n 0 r.array k i (decide (k > 0))
    (k-1) r.write.array r.write.array (k-1) (k-1) (i+1) (i+1) r.write.array
    (decide (n > 0)) (decide (k-1 > 0)) r.write.write.array r.write.write.array 1
    r.write.write.array
    h.input p.typed p.write.typed rfl rfl rfl h.input rfl (by decide) r.typed h.left h.total
    h.inv rfl h.guard h.output r.write.typed rfl rfl rfl rfl rfl h.output rfl h.add rfl h.add
    r.write.typed h.inner rfl (.inr rfl) (fun e => absurd e (by decide)) (fun _ => test) (fun _ => rfl)
    (fun _ => took) (fun _ => r.write.write.typed) (fun _ => rfl) (fun _ => rfl)
    (fun e => absurd e (by decide)) (fun _ => rfl)
  have down := rank n p.array p.write.array p.write.array n 0 r.array k i (decide (k > 0))
    (k-1) r.write.array r.write.array (k-1) (k-1) (i+1) (i+1) r.write.array
    (decide (n > 0)) (decide (k-1 > 0)) r.write.write.array r.write.write.array 1
    r.write.write.array
    h.input p.typed p.write.typed rfl rfl rfl h.input rfl (by decide) r.typed h.left h.total
    h.inv rfl h.guard h.output r.write.typed rfl rfl rfl rfl rfl h.output rfl h.add rfl h.add
    r.write.typed h.inner rfl (.inr rfl) (fun e => absurd e (by decide)) (fun _ => test) (fun _ => rfl)
    (fun _ => took) (fun _ => r.write.write.typed) (fun _ => rfl) (fun _ => rfl)
    (fun e => absurd e (by decide)) (fun _ => rfl) kept
  exact ⟨⟨h.input,h.output,h.add,kept⟩,down⟩

theorem on_continue (establish : goal23) (rank : goal24) (p r : Input) (h : After n k i)
    (test : decide (n > 0) = true) (took : decide (k-1 > 0) = false) : Advance n k i := by
  have kept := establish n p.array p.write.array p.write.array n 0 r.array k i (decide (k > 0))
    (k-1) r.write.array r.write.array (k-1) (k-1) (i+1) (i+1) r.write.array
    (decide (n > 0)) (decide (k-1 > 0))
    h.input p.typed p.write.typed rfl rfl rfl h.input rfl (by decide) r.typed h.left h.total
    h.inv rfl h.guard h.output r.write.typed rfl rfl rfl rfl rfl h.output rfl h.add rfl h.add
    r.write.typed h.inner rfl test rfl took
  have down := rank n p.array p.write.array p.write.array n 0 r.array k i (decide (k > 0))
    (k-1) r.write.array r.write.array (k-1) (k-1) (i+1) (i+1) r.write.array
    (decide (n > 0)) (decide (k-1 > 0))
    h.input p.typed p.write.typed rfl rfl rfl h.input rfl (by decide) r.typed h.left h.total
    h.inv rfl h.guard h.output r.write.typed rfl rfl rfl rfl rfl h.output rfl h.add rfl h.add
    r.write.typed h.inner rfl test rfl took kept
  exact ⟨⟨h.input,h.output,h.add,kept⟩,down⟩

structure Pass (n k i : Int) : Prop where
  pre : 0 < k
  after : After n k i
  inner_test : decide (n > 0) = true
  leave : decide (k-1 > 0) = true → Advance n k i
  resume : decide (k-1 > 0) = false → Advance n k i

theorem iteration (accepted : suffix) (p r : Input) (h : Header n k i)
    (test : decide (k > 0) = true) : Pass n k i := by
  obtain ⟨_,leave,ld,pre,inc,start,resume,rd,_,sub,post⟩ := accepted
  have call := guard_true pre p r h test
  obtain ⟨z,hz,eq⟩ := helper sub post r h.left call
  have step := body inc start p r h test hz eq
  have enters : decide (n > 0) = true := by
    have lo := h.total.1
    have total := h.inv
    exact decide_eq_true (by omega)
  exact ⟨call,step,enters,on_break leave ld p r step enters,
    on_continue resume rd p r step enters⟩

#print axioms on_break
#print axioms on_continue
#print axioms iteration
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Steps
