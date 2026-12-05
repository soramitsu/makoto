import SlotArguments
import StoreEffects

namespace Norito.Release.SlotArguments
open Norito.Release.LinkSlotMemory Norito.Release.StoreEffects

/-- Apply the decoded byte write directly to the heap. Register provenance fixes its
    physical base; a mapped state loan or the callee's own stack bounds its full width. -/
theorem physicalStore {roots : Roots} {s : Site} {regs : Regs} {owns : Bool} {bytes : Nat → Nat}
    {op : Store} (base : s.base ≠ 31)
    (addr : regs s.base + BitVec.ofInt 64 s.offset = BitVec.ofInt 64 (roots s.root + s.rootOffset))
    (shape : decodeWrite s.word = some (.immediate s.base s.offset s.width))
    (bound : if s.root == 31 then s.rootOffset+s.width ≤ limit owns
             else 0 ≤ s.rootOffset ∧ s.rootOffset+s.width ≤ bytes s.root)
    (decoded : StoreEffects.decode s.word = some (some op))
    (top : Nat) (valid : top ≤ 2^64)
    (mapped : 0 ≤ roots s.root+s.rootOffset ∧ roots s.root+s.rootOffset < 2^64)
    (stack : roots 31 + limit owns ≤ (top : Int)-8)
    (loan : s.root ≠ 31 → roots s.root + bytes s.root ≤ 2^64 ∧
        (roots s.root + bytes s.root ≤ (top : Int)-8 ∨ (top : Int) ≤ roots s.root))
    (vec : Nat → BitVec 128) (sp : W) (mem : Guards.Memory) (p : Nat)
    (lo : top-8 ≤ p) (hi : p < top) :
    execute op regs vec sp mem (BitVec.ofNat 64 p) = mem (BitVec.ofNat 64 p) := by
  have data : op.base = s.base ∧ op.offset = .imm s.offset ∧ op.width = s.width := by
    simp [StoreEffects.decode,shape] at decoded
    subst op
    exact ⟨rfl,rfl,rfl⟩
  have physical : ((address op regs sp).toNat : Int) = roots s.root+s.rootOffset := by
    simp only [address,baseValue,data,base,if_false,addr,BitVec.toNat_ofInt]
    rw [Int.emod_eq_of_lt mapped.1 (by simpa using mapped.2)]
    exact Int.toNat_of_nonneg mapped.1
  have pNat : (BitVec.ofNat 64 p).toNat = p := Nat.mod_eq_of_lt (by omega)
  apply outside
  · rw [data.2.2]
    by_cases h : s.root = 31
    · simp [h] at bound physical; omega
    · simp [h] at bound
      obtain ⟨room,_⟩ := loan h
      omega
  · rw [data.2.2,pNat]
    by_cases h : s.root = 31
    · simp [h] at bound physical; omega
    · simp [h] at bound
      obtain ⟨_,disjoint⟩ := loan h
      omega
end Norito.Release.SlotArguments
