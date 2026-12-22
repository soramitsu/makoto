import CarryBodyProof
import CarryBodyObserved

/-! The observed rows are regenerated from the pinned source bytes.
The two closed reductions establish that the rows were completely
read and produce the claimed expression trees. The remaining proofs
quantify over operands, widths and carry, without executing a sample. -/
namespace NiuePay.CarryBody
open Observed
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

/-- The C cell operations used by the reader require a two-field
return value, a value copy of ztup0 and a scalar copy of ztup1.
CREATE and KILL must manage precisely the dynamic first field. -/
def tupleOps : Rows := [
  ["struct ztuple_z8z5bvzCz0z5bv4z9 {"],
  ["lbits ztup0;"],["uint64_t ztup1;"],["};"],
  ["static void COPY(ztuple_z8z5bvzCz0z5bv4z9)(struct ztuple_z8z5bvzCz0z5bv4z9 *rop, const struct ztuple_z8z5bvzCz0z5bv4z9 op) {"],
  ["COPY(lbits)(&rop->ztup0, op.ztup0);"],["rop->ztup1 = op.ztup1;"],["}"],
  ["static void CREATE(ztuple_z8z5bvzCz0z5bv4z9)(struct ztuple_z8z5bvzCz0z5bv4z9 *op) {CREATE(lbits)(&op->ztup0);}"],
  ["static void RECREATE(ztuple_z8z5bvzCz0z5bv4z9)(struct ztuple_z8z5bvzCz0z5bv4z9 *op) {RECREATE(lbits)(&op->ztup0);}"],
  ["static void KILL(ztuple_z8z5bvzCz0z5bv4z9)(struct ztuple_z8z5bvzCz0z5bv4z9 *op) {KILL(lbits)(&op->ztup0);}"]]

def generated (ops : Rows) (add zero slice : C.Proc) : Option Result := do
  guard (ops == tupleOps)
  C.read add zero slice

theorem sourceBody : Source.read helpers source = some (form false) := by decide +kernel
theorem generatedBody :
    generated layout zAddWithCarry zIsZero zinteger_subrange = some (form true) := by
  decide +kernel

def run (c : Bool) (σ : Args) : Option (Nat × Nat) := do
  let body ← if c then generated layout zAddWithCarry zIsZero zinteger_subrange
    else Source.read helpers source
  output c σ body

theorem agrees (c : Bool) (k a b ci : Nat)
    (ha : a < 2^(k+1)) (hb : b < 2^(k+1)) (one : ci ≤ 1) :
    run c ⟨k+1,a,b,ci⟩ = some (SailAddition.addWithCarry (k+1) a b ci) := by
  cases c <;> simp only [run,Bool.false_eq_true,if_false,if_true,sourceBody,generatedBody,
    bind,Option.bind_some,arithmetic _ k a b ci ha hb one]

theorem same (k a b ci : Nat) (ha : a < 2^(k+1)) (hb : b < 2^(k+1)) (one : ci ≤ 1) :
    run true ⟨k+1,a,b,ci⟩ = run false ⟨k+1,a,b,ci⟩ := by
  rw [agrees true k a b ci ha hb one,agrees false k a b ci ha hb one]

/-- The caller truncates the two operands and optionally complements
the second one. This includes both add-with-carry and subtract-with-borrow. -/
def call (c : Bool) (w x y ci : Nat) (minus : Bool) :=
  run c ⟨w,x % 2^w,if minus then 2^w - 1 - y % 2^w else y % 2^w,ci⟩

theorem implements (c : Bool) (k x y ci : Nat) (minus : Bool) (one : ci ≤ 1) :
    call c (k+1) x y ci minus = some (RetailDecode.arithmetic (k+1) x y ci minus) := by
  rw [call,SailAddition.arithmeticEq k x y ci minus one]
  have positive := Nat.two_pow_pos (k+1)
  apply agrees c k _ _ ci (Nat.mod_lt _ positive) _ one
  split
  · omega
  · exact Nat.mod_lt _ positive

#print axioms sourceBody
#print axioms generatedBody
#print axioms agrees
#print axioms same
#print axioms implements
end NiuePay.CarryBody
