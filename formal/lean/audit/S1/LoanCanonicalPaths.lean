import LoanCanonicalClaims
import LoanCanonicalTyped

/-! Instantiate the live statements of the 29-goal release at the
actual arguments before and after the additional dispatch. The tests
of the unchanged left slot agree, so a continue inside the inner loop
is unreachable. No live step uses that inconsistent premise. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Release
open Control Steps
open Lengths.SourceValues (Octet)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

def Live := claim17 ∧ claim18 ∧ claim19 ∧ claim20 ∧ claim21 ∧ claim22 ∧
  claim25 ∧ claim26 ∧ claim27 ∧ claim28 ∧ claim29

theorem live : Live :=
  ⟨proof17,proof18,proof19,proof20,proof21,proof22,proof25,proof26,proof27,proof28,proof29⟩

structure Updated (x k i : Int) : Prop extends Header x k i where
  test : decide (k > 0) = true
  output : Octet (k-1)
  add : Word (i+1)

variable {x k i : Int}

theorem prepare (inc : claim21) (p r : Steps.Input) (h : Header x k i)
    (test : decide (k > 0) = true) {z : Int} (hz : Octet z) (answer : z = k-1) :
    Updated x k i := by
  have fit := inc x p.array p.write.array p.write.array x 0 r.array k i (decide (k > 0))
    z r.write.array r.write.array z z h.input p.typed p.write.typed rfl rfl rfl
    h.input rfl (by decide) r.typed h.left h.total h.inv rfl test hz r.write.typed
    rfl answer rfl rfl rfl hz
  subst z
  exact ⟨h,test,hz,fit⟩

theorem resume (keep : claim25) (rank : claim26) (p r : Steps.Input) (h : Updated x k i)
    (took : decide (k-1 > 0) = false) : Advance x k i := by
  have inv := keep x p.array p.write.array p.write.array x 0 r.array k i (decide (k > 0))
    (k-1) r.write.array r.write.array (k-1) (k-1) (i+1) (i+1)
    r.write.write.array r.write.write.array (decide (k-1 > 0))
    h.input p.typed p.write.typed rfl rfl rfl h.input rfl (by decide) r.typed
    h.left h.total h.inv rfl h.test h.output r.write.typed rfl rfl rfl rfl rfl h.output
    rfl h.add rfl h.add r.write.write.typed rfl rfl rfl took
  have down := rank x p.array p.write.array p.write.array x 0 r.array k i (decide (k > 0))
    (k-1) r.write.array r.write.array (k-1) (k-1) (i+1) (i+1)
    r.write.write.array r.write.write.array (decide (k-1 > 0))
    h.input p.typed p.write.typed rfl rfl rfl h.input rfl (by decide) r.typed
    h.left h.total h.inv rfl h.test h.output r.write.typed rfl rfl rfl rfl rfl h.output
    rfl h.add rfl h.add r.write.write.typed rfl rfl rfl took inv
  exact ⟨⟨h.input,h.output,h.add,inv⟩,down⟩

theorem leave (start : claim22) (keep : claim18) (rank : claim19)
    (p r : Steps.Input) (h : Updated x k i) (positive : decide (x > 0) = true)
    (took : decide (k-1 > 0) = true) : Advance x k i := by
  have inv := start x p.array p.write.array p.write.array x 0 r.array k i (decide (k > 0))
    (k-1) r.write.array r.write.array (k-1) (k-1) (i+1) (i+1)
    r.write.write.array r.write.write.array (decide (k-1 > 0))
    h.input p.typed p.write.typed rfl rfl rfl h.input rfl (by decide) r.typed
    h.left h.total h.inv rfl h.test h.output r.write.typed rfl rfl rfl rfl rfl h.output
    rfl h.add rfl h.add r.write.write.typed rfl rfl rfl took
  have next := keep x p.array p.write.array p.write.array x 0 r.array k i (decide (k > 0))
    (k-1) r.write.array r.write.array (k-1) (k-1) (i+1) (i+1)
    r.write.write.array r.write.write.array (decide (k-1 > 0)) r.write.write.array
    (decide (x > 0)) (decide (k-1 > 0)) r.write.write.write.array r.write.write.write.array
    1 r.write.write.write.array
    h.input p.typed p.write.typed rfl rfl rfl h.input rfl (by decide) r.typed
    h.left h.total h.inv rfl h.test h.output r.write.typed rfl rfl rfl rfl rfl h.output
    rfl h.add rfl h.add r.write.write.typed rfl rfl rfl took
    (fun _ => r.write.write.typed) (fun _ => inv) (fun _ => rfl) (fun _ => .inr rfl)
    (fun _ e => absurd e (by decide)) (fun _ _ => positive) (fun _ _ => rfl) (fun _ _ => took)
    (fun _ _ => r.write.write.write.typed) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ e => absurd e (by decide)) (fun _ _ => rfl)
  have down := rank x p.array p.write.array p.write.array x 0 r.array k i (decide (k > 0))
    (k-1) r.write.array r.write.array (k-1) (k-1) (i+1) (i+1)
    r.write.write.array r.write.write.array (decide (k-1 > 0)) r.write.write.array
    (decide (x > 0)) (decide (k-1 > 0)) r.write.write.write.array r.write.write.write.array
    1 r.write.write.write.array
    h.input p.typed p.write.typed rfl rfl rfl h.input rfl (by decide) r.typed
    h.left h.total h.inv rfl h.test h.output r.write.typed rfl rfl rfl rfl rfl h.output
    rfl h.add rfl h.add r.write.write.typed rfl rfl rfl took
    (fun _ => r.write.write.typed) (fun _ => inv) (fun _ => rfl) (fun _ => .inr rfl)
    (fun _ e => absurd e (by decide)) (fun _ _ => positive) (fun _ _ => rfl) (fun _ _ => took)
    (fun _ _ => r.write.write.write.typed) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ e => absurd e (by decide)) (fun _ _ => rfl) next
  exact ⟨⟨h.input,h.output,h.add,next⟩,down⟩

theorem turn (accepted : Live) (p r : Steps.Input) (h : Header x k i)
    (test : decide (k > 0) = true) : Pass x k i := by
  obtain ⟨_,kept,rank,pre,inc,init,resumed,down,_,sub,post⟩ := accepted
  have call := guard_true pre p r h test
  obtain ⟨z,hz,eq⟩ := helper sub post r h.left call
  have step := prepare inc p r h test hz eq
  have pos : decide (x > 0) = true := by
    have := h.inv
    have := h.total.1
    exact decide_eq_true (by omega)
  have stays := leave init kept rank p r step pos
  have jumps := resume resumed down p r step
  have result : Advance x k i := by
    cases g : decide (k-1 > 0) with
    | false => exact jumps g
    | true => exact stays g
  exact ⟨call,⟨h,test,step.output,step.add,result.1.inv⟩,pos,stays,jumps⟩

theorem rules (accepted : Live) : Rules := by
  have all := accepted
  obtain ⟨first,_,_,_,_,_,_,_,last,_,_⟩ := accepted
  exact ⟨fun p _ h => entry first p h,fun p r _ _ _ h g => turn all p r h g,
    fun p r _ _ _ h g => Steps.returns last p r h g⟩

#print axioms prepare
#print axioms resume
#print axioms leave
#print axioms turn
#print axioms rules
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Release
