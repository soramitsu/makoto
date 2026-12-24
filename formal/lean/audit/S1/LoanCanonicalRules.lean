import LoanCanonicalInfer

/-! Discharge the fixed arithmetic conditions from decoded contracts
and the result of each physical step, without an inventory premise. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical
open Control Steps
open Contracts
open Lengths.SourceValues (Octet)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

namespace Infer

variable {p : Schema.Program} {f : Fragment} {fuel size : Nat}

theorem advance (link : Interface p) (ok : Accepted p f fuel size)
    {x k y : Int} (h : Header x k y) (active : decide (k > 0) = true)
    (r : Steps.Input) (s : Frame) (o : Choice) :
    Pass x k y ∧ ∃ t z,
      invoke p o.val (retained s k r.value) .step = some t ∧
      Satisfied (argument k r.value) none Contracts.helper.pre ∧
      t 1 = some r.write.value ∧ Contracts.number (t 5) = some z ∧
      Header x z (y+1) ∧ z < k := by
  obtain ⟨t,z,ran,pre,write,read,eq,fit⟩ :=
    effect ok.step (helper_safe link ok.step) s r o h.left active
  have positive := of_decide_eq_true active
  have total := h.inv
  have lo := h.total.1
  have hi := h.input.2
  have sum : Word (y+1) := by unfold Word; omega
  have next : Header x z (y+1) := ⟨h.input,fit,sum,by omega⟩
  have down : z < k := by omega
  refine ⟨?_,t,z,ran,pre,write,read,next,down⟩
  subst z
  have edge : Advance x k y := ⟨next,h.left.1,down⟩
  exact ⟨positive,⟨h,active,fit,sum,next.inv⟩,decide_eq_true (by omega),
    fun _ => edge,fun _ => edge⟩

theorem generate (link : Interface p) (ok : accepts p f fuel size = true) : Rules :=
  ⟨fun _ _ h => initial h,
    fun a r x _ _ h g => (advance link (exact_test.mp ok) h g r
      (argument x a.value) (Traced.Order.plain 0)).1,
    fun _ _ _ _ _ h g => stopped h g⟩

def Outcome (p : Schema.Program) (n : Nat) (r : Steps.Input) (v : Option Value) (s : Frame) :=
  contract n r.write.value v s ∧ ∃ pre post, promises p = some (pre,post) ∧
    Satisfied (argument n r.value) none pre ∧ Satisfied (argument n r.value) v post

theorem all_schedules (link : Interface p) (ok : accepts p f fuel size = true)
    {n : Nat} (fit : n ≤ 255) (r : Steps.Input) :
    Frames.Complete p 9 fuel f size (argument n r.value) (Outcome p n r) := by
  have checks := exact_test.mp ok
  have rules := generate link ok
  have full := Frames.family link checks.slots checks.room checks.code rules fit r
  apply Frames.scope checks.slots checks.code
  apply Frames.strengthen (o := Traced.Order.plain) full.full
  have good := arbitrary_body link
    (valid checks.slots checks.room checks.code rules fit r) rfl Traced.Order.plain
  obtain ⟨code,v,t,i,body,h,result⟩ := good
  refine ⟨code,v,t,i,body,⟨h,_,_,checks.count,?_,?_⟩,result⟩
  · simp [Satisfied]
  · simp [Satisfied,countClaim,CoreVC.eval,Bridge.compute,scalarState,Contracts.number,h.1,
      Value.num,argument,bindArray,setSlot]

theorem from_bytes {raw : Windows.CoreBytes.Bytes}
    (read : Windows.CoreBytes.Projected raw Schema.decode p)
    (link : Interface p) (ok : accepts p f fuel size = true)
    {n : Nat} (fit : n ≤ 255) (r : Steps.Input) :
    ∀ q, Windows.CoreBytes.Projected raw Schema.decode q →
      Frames.Complete q 9 fuel f size (argument n r.value) (Outcome q n r) := by
  intro q same
  cases read.unique same
  exact all_schedules link ok fit r

#print axioms advance
#print axioms generate
#print axioms all_schedules
#print axioms from_bytes
end Infer
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical
