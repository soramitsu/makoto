import SlotScalar@0@Spill
import SlotScalarStore
open SlotScalar@0@
open Norito.Release
namespace SlotScalar@0@Native
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
def wordAt : Nat → Nat
@4@
  | _ => 0
def sizeAt (pc : Nat) := ((StoreEffects.decode (wordAt pc)).join).map StoreEffects.Store.width
def footprints : List (Nat × Nat) := [@5@]
theorem checkedWidths : footprints.all (fun x => decide (sizeAt x.1 = some x.2 ∧ 0 < x.2 ∧ x.2 < 2^64)) = true := by decide +kernel
theorem nativeBytes @1@ (valid : domain @2@ = true)
    (e : Access) (member : e ∈ events @2@) (live : e.guard = true)
    (op : StoreEffects.Store) (fetched : StoreEffects.decode (wordAt e.pc) = some (some op))
    (regs : Nat → W) (vec : Nat → BitVec 128) (sp : W) (mem : Guards.Memory) (out top : Nat)
    (address : StoreEffects.address op regs sp = BitVec.ofNat 64 out + e.offset)
    (mapped : out+@3@.toNat ≤ 2^64) (apart : out+@3@.toNat ≤ top-8 ∨ top ≤ out)
    (p : W) (lo : top-8 ≤ p.toNat) (hi : p.toNat < top) :
    StoreEffects.execute op regs vec sp mem p = mem p := by
  have sizes : (events @2@).map (fun x => (x.pc,x.size)) = footprints := rfl
  have shape : (e.pc,e.size) ∈ footprints := sizes ▸ List.mem_map_of_mem (f := fun x => (x.pc,x.size)) member
  obtain ⟨matchSize,pos,small⟩ := of_decide_eq_true (List.all_eq_true.mp checkedWidths (e.pc,e.size) shape)
  have width : op.width = e.size := by simpa [sizeAt,fetched,Option.join] using matchSize
  have bounds := List.all_eq_true.mp (checked @2@ valid).2 e member
  simp only [inside,live,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at bounds
  have room : (BitVec.ofNat 64 e.size).toNat ≤ (@3@-e.offset).toNat := bounds.2
  rw [BitVec.toNat_sub_of_le bounds.1,show (BitVec.ofNat 64 e.size).toNat=e.size from Nat.mod_eq_of_lt small] at room
  exact ScalarStore.byteUnchanged out top address bounds.1 (width ▸ room) (width ▸ pos) mapped apart p lo hi
end SlotScalar@0@Native
open Lean in
run_cmd do
  let allowed := #[`propext,`Quot.sound,`Classical.choice] ++ (← collectAxioms ``SlotScalar@0@.checked)
  for ax in ← collectAxioms ``SlotScalar@0@Native.nativeBytes do
    unless allowed.contains ax do throwError "unexpected axiom {ax}"
