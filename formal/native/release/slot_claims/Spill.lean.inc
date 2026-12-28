import SlotScalar@0@Proof
open SlotScalar@0@
namespace SlotScalar@0@Spill
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

theorem savedBytes @1@ (valid : domain @2@ = true)
    (e : Access) (member : e ∈ events @2@) (live : e.guard = true)
    (out top : Nat) (mapped : out+@3@.toNat ≤ 2^64)
    (separate : out+@3@.toNat ≤ top-8 ∨ top ≤ out)
    (old new : W → BitVec 8)
    (write : ∀ q : W, q.toNat < (BitVec.ofNat 64 out + e.offset).toNat ∨
      (BitVec.ofNat 64 out + e.offset).toNat+e.size ≤ q.toNat → new q = old q)
    (p : W) (lo : top-8 ≤ p.toNat) (hi : p.toNat < top) : new p = old p := by
  have sizes : (events @2@).all (fun x => decide (0 < x.size ∧ x.size < 2^64)) = true := rfl
  have size := of_decide_eq_true (List.all_eq_true.mp sizes e member)
  exact intact (checked @2@ valid).2 e member live out top mapped separate old new write p lo hi size.2 size.1
end SlotScalar@0@Spill
open Lean in
run_cmd do
  let allowed := #[`propext,`Quot.sound,`Classical.choice] ++ (← collectAxioms ``SlotScalar@0@.checked)
  for ax in ← collectAxioms ``SlotScalar@0@Spill.savedBytes do
    unless allowed.contains ax do throwError "unexpected axiom {ax}"
