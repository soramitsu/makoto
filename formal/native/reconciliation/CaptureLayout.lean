import CaptureSafety

/-!
One possible nonoverlapping layout for the million receipts. SP is at
1 MiB and the input begins at 2 MiB. Starting at 256 MiB, column bases
are 8 MiB apart, enough for the widest element at final capacity. These
addresses witness the model premises independently of any allocator.
-/
namespace NiuePay.A64.Deferred.Capture.Example
open NiuePay.Batch (Word stride)
open ColumnMemory

def stack : Word := 1048576
def input : Word := 2097152
def buffers : Bases := fun c => BitVec.ofNat 64 (268435456 + 8388608 * c)

private theorem addr {c : Nat} (hc : c < 8) :
    (buffers c).toNat = 268435456 + 8388608 * c := by
  rw [buffers, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem bound {c : Nat} (hc : c < 8) :
    (extent buffers c).stop ≤ 268435456 + 8388608 * (c + 1) := by
  change (buffers c).toNat + 1048576 * stride (wide c) ≤ _
  rw [addr hc]
  cases wide c <;> simp [stride] <;> omega

theorem layout : Layout stack buffers := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, ?_, ?_, ?_⟩
  · intro c hc
    have := bound hc
    omega
  · intro c hc
    rw [addr hc]
    cases wide c <;> simp [stride] <;> omega
  · intro c hc d hd ne
    change (extent buffers c).stop ≤ (buffers d).toNat ∨
      (extent buffers d).stop ≤ (buffers c).toNat
    rw [addr hc, addr hd]
    have stopC := bound hc
    have stopD := bound hd
    omega
  · intro c hc
    right
    change 1049680 ≤ (buffers c).toNat
    rw [addr hc]
    omega

theorem room : input.toNat + 160000000 < 2^64 := by decide

theorem aligned : input.toNat % 8 = 0 := by decide

theorem frame : (receipts input).separate (arena stack) := by right; decide

theorem apart : ∀ c, c < 8 → (receipts input).separate (extent buffers c) := by
  intro c hc
  left
  change 162097152 ≤ (buffers c).toNat
  rw [addr hc]
  omega

#print axioms layout
#print axioms room
#print axioms aligned
#print axioms frame
#print axioms apart
end NiuePay.A64.Deferred.Capture.Example
