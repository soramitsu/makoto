import BoundaryResult

/-!
The helper tests the loaded length for equality with capacity before
the indexed store. The supplied allocations are allowed to have unequal
capacities and the eight old lengths need not agree. Address arithmetic
uses the low 64 bits, just as in the register model of the adapter.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Pusher
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option format.width 200

def target (v : Vectors) (b : Bases) (c : Nat) : Word :=
  address (b c) (BitVec.ofNat 64 (v c).len) (wide c)

structure Safe (v : Vectors) (b : Bases) (r : Row) (c : Nat) : Prop where
  capacity : (BitVec.ofNat 64 (v c).cap).toNat = (v c).cap
  index : (BitVec.ofNat 64 (v c).len).toNat = (v c).len
  guard : BitVec.ofNat 64 (v c).len ≠ BitVec.ofNat 64 (v c).cap
  increment : (BitVec.ofNat 64 (v c).len + 1).toNat = (v c).len + 1
  size : (append stores v r c).len = (v c).len + 1
  stable : (append stores v r c).cap = (v c).cap
  start : (target v b c).toNat = (b c).toNat + (v c).len * stride (wide c)
  aligned : (target v b c).toNat % stride (wide c) = 0
  bytes : ∀ i, i < stride (wide c) →
    let q := offset (target v b c) i
    q.toNat = (b c).toNat + (v c).len * stride (wide c) + i ∧
    (allocation v b c).contains q ∧
    (∀ d, d < 8 → c ≠ d → ¬(allocation v b d).contains q) ∧
    (append stores v r c).bytes (q.toNat - (b c).toNat) = some (rowByte r c i)
  other : ∀ k, k < (v c).len * stride (wide c) ∨
      (v c).len * stride (wide c) + stride (wide c) ≤ k →
    (append stores v r c).bytes k = (v c).bytes k

variable {v : Vectors} {b : Bases}

theorem allocated (a : Allocated v b) (ok : spare v = true) (r : Row) :
    Allocated (append stores v r) b := by
  have eq (c : Nat) (hc : c < 8) :
      allocation (append stores v r) b c = allocation v b c := by
    simp only [allocation, each v r c hc, push, noGrowth ok c hc]
  refine ⟨?_,a.aligned,?_⟩
  · intro c hc
    rw [eq c hc]
    exact a.fits c hc
  · intro c hc d hd ne
    rw [eq c hc,eq d hd]
    exact a.apart c hc d hd ne

-- The two byte columns address [X8,X21]. All six limb columns
-- address [X8,index,LSL #3], using X21 or X22 as the index.
private theorem exactIndex (base : Word) (len : Nat) (w : Bool)
    (bound : base.toNat + len * stride w < 2^64) :
    (address base (BitVec.ofNat 64 len) w).toNat = base.toNat + len * stride w := by
  cases w
  · change base.toNat + len * 1 < 2^64 at bound
    rw [Nat.mul_one] at bound
    rw [show address base (BitVec.ofNat 64 len) false = offset base len by rfl,position bound]
    exact (congrArg (base.toNat + ·) (Nat.mul_one len)).symm
  · change base.toNat + len * 8 < 2^64 at bound
    change (base + (BitVec.ofNat 64 len <<< 3)).toNat = base.toNat + len * 8
    rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : len < 2^64)]
    change (base.toNat + len * 8 % 2^64) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega : len * 8 < 2^64),Nat.mod_eq_of_lt bound]

theorem safe (a : Allocated v b) (ok : spare v = true) (r : Row)
    (c : Nat) (hc : c < 8) : Safe v b r c := by
  have space := (spareEq v).mp ok c hc
  have full : (b c).toNat + (v c).cap * stride (wide c) < 2^64 := a.fits c hc
  have cap : (v c).cap < 2^64 := by
    unfold stride at full
    split at full <;> omega
  have index := Boundary.fits (n := (v c).len) (by omega)
  have capacity := Boundary.fits cap
  unfold Boundary.reg at index capacity
  have step := Nat.mul_le_mul_right (stride (wide c)) space
  rw [Nat.succ_mul] at step
  have start : (target v b c).toNat = (b c).toNat + (v c).len * stride (wide c) :=
    exactIndex _ _ _ (by omega)
  refine ⟨capacity,index,?_,?_,?_,?_,start,?_,?_,?_⟩
  · intro eq
    exact (Nat.ne_of_lt space) (index.symm.trans ((congrArg BitVec.toNat eq).trans capacity))
  · rw [BitVec.toNat_add,index]
    exact Nat.mod_eq_of_lt (by change (v c).len + 1 < 2^64; omega)
  · rw [each v r c hc]
    rfl
  · simp only [each v r c hc,push,noGrowth ok c hc]
  · rw [start,Nat.add_mod,a.aligned c hc,Nat.mul_mod_left,Nat.zero_add,Nat.zero_mod]
  · intro i hi
    have addr : (offset (target v b c) i).toNat =
        (b c).toNat + (v c).len * stride (wide c) + i := by
      rw [position (by omega),start]
    have inside : (allocation v b c).contains (offset (target v b c) i) := by
      rw [Region.contains,addr]
      change (b c).toNat ≤ _ ∧ _ < (b c).toNat + (v c).cap * stride (wide c)
      omega
    refine ⟨addr,inside,fun d hd ne => away (a.apart c hc d hd ne) inside,?_⟩
    rw [addr,Nat.add_assoc,Nat.add_sub_cancel_left,each v r c hc]
    simp [push,hi]
  · intro k hk
    simp only [each v r c hc,push,noGrowth ok c hc,if_neg (show ¬
      ((v c).len * stride (wide c) ≤ k ∧ k < (v c).len * stride (wide c) + stride (wide c))
      by omega)]

#print axioms allocated
#print axioms safe
end NiuePay.A64.Deferred.Capture.Projection.Pusher
