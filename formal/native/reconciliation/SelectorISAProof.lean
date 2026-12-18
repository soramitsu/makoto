import SelectorISA

namespace NiuePay.Selector.ISA
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 32768

theorem result (kind : Bytes) : run code kind = some (measured.value kind) := by
  rfl

theorem count (kind : Bytes) :
    (run code kind).map BitVec.toNat = some (changes kind 256) := by
  rw [result, Option.map_some, measuredCount]

theorem agreement (size flags : BitVec 64) (kind : Bytes) (shape : flags = size) :
    execute archived size kind =
      (run code kind).map (fun x => decide (1024 ≤ flags.toNat ∧ 96 ≤ x.toNat)) ∧
    (1024 ≤ flags.toNat → ∀ j : Nat, j < 257 → j < size.toNat) := by
  rw [result, Option.map_some]
  exact measuredResult size flags kind shape

#print axioms result
#print axioms count
#print axioms agreement
end NiuePay.Selector.ISA
