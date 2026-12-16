import CaptureReceipt
import CaptureVector

/-!
Read the 160-byte receipt array with the measured byte countdown.
The executable takes only a pointer, a count and memory. The list of
typed receipts is used in the correctness statement.
-/
namespace NiuePay.A64.Deferred.Capture
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Source (m : Memory) (p : Word) (rs : List Receipt) : Prop where
  fits : p.toNat + rs.length * 160 < 2^64
  aligned : p.toNat % 8 = 0
  fields : ∀ k r, rs[k]? = some r → AtReceipt m (offset p (k*160)) r

def drive (ops : List Store) (m : Memory) : Nat → Word → Word → Vectors → Option Vectors
  | 0, _, left, vs => if left = 0 then some vs else none
  | fuel+1, cursor, left, vs => do
    if left = 0 then none else
      let row ← loadRow m (cursor - 64)
      drive ops m fuel (cursor+160) (left-160) (append ops vs row)

def construct (ops : List Store) (m : Memory) (p count : Word) : Option Vectors :=
  let timesFive := count + (count <<< 2)
  drive ops m count.toNat (p+64) (timesFive <<< 5) empty

variable {m : Memory} {p : Word} {r : Receipt} {rs : List Receipt}

theorem countdown (n : Word) :
    ((n + (n <<< 2)) <<< 5) = BitVec.ofNat 64 (n.toNat * 160) := by
  rw [BitVec.toNat_eq, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.add_mod_mod, Nat.mod_mul_mod]
  congr 1
  omega

theorem consumed (src : Source m p (r :: rs)) :
    loadRow m p = some (project r) ∧ Source m (p+160) rs := by
  have first := src.fields 0 r rfl
  have same : offset p (0*160) = p := BitVec.add_zero p
  rw [same] at first
  have room := src.fits
  have align := src.aligned
  rw [List.length_cons, Nat.succ_mul] at room
  have pos : (p+160).toNat = p.toNat + 160 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (show p.toNat + 160 < 2^64 by omega)
  refine ⟨loaded first, ⟨by omega, by omega, ?_⟩⟩
  intro k t found
  have eq : offset (p+160) (k*160) = offset p ((k+1)*160) := by
    rw [offset, offset, Nat.succ_mul, Nat.add_comm (k*160), BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  rw [eq]
  exact src.fields (k+1) t found

theorem iterations (src : Source m p rs) {vs : Vectors} {prior : List Row}
    (ok : Represents vs prior) :
    ∃ final, drive stores m rs.length (p+64) (BitVec.ofNat 64 (rs.length*160)) vs = some final ∧
      Represents final (prior ++ rs.map project) := by
  induction rs generalizing p vs prior with
  | nil => exact ⟨vs, rfl, by simpa using ok⟩
  | cons a rest ih =>
    obtain ⟨read, later⟩ := consumed src
    obtain ⟨final, run, packed⟩ := ih later (advanced ok (project a))
    refine ⟨final, ?_, by simpa using packed⟩
    have room := src.fits
    rw [List.length_cons, Nat.succ_mul] at room
    have nonzero : BitVec.ofNat 64 (rest.length * 160 + 160) ≠ (0 : Word) := by
      rw [Ne, BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      change ¬_ = 0
      omega
    have cursor : p + 64 + 160 = p + 160 + 64 := by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [List.length_cons, Nat.succ_mul, drive, if_neg nonzero, BitVec.add_sub_cancel, read]
    simp only [Option.bind_eq_bind, Option.bind_some, cursor, BitVec.ofNat_add]
    rw [show BitVec.ofNat 64 (rest.length * 160) + BitVec.ofNat 64 160 - 160 =
      BitVec.ofNat 64 (rest.length * 160) from BitVec.add_sub_cancel _ (160 : Word)]
    exact run

theorem columns (src : Source m p rs) (size : rs.length = 1000000) :
    ∃ v, construct stores m p 1000000 = some v ∧ Represents v (rs.map project) := by
  obtain ⟨vs, result, ok⟩ := iterations src initial
  refine ⟨vs, ?_, by simpa using ok⟩
  rw [size] at result
  rw [construct, countdown]
  exact result

#print axioms countdown
#print axioms consumed
#print axioms iterations
#print axioms columns
end NiuePay.A64.Deferred.Capture
