
abbrev W := BitVec 64
structure Access where
  pc : Nat
  guard : Bool
  offset : W
  size : Nat

def inside (cap : W) (e : Access) :=
  !e.guard || (decide (e.offset ≤ cap) && decide (BitVec.ofNat 64 e.size ≤ cap-e.offset))

theorem intact {cap : W} {es : List Access} (all : es.all (inside cap) = true)
    (e : Access) (member : e ∈ es) (used : e.guard = true)
    (out top : Nat) (mapped : out+cap.toNat ≤ 2^64) (different : out+cap.toNat ≤ top-8 ∨ top ≤ out)
    (old new : W → BitVec 8)
    (write : ∀ q : W, q.toNat < (BitVec.ofNat 64 out + e.offset).toNat ∨
      (BitVec.ofNat 64 out + e.offset).toNat+e.size ≤ q.toNat → new q = old q)
    (p : W) (lo : top-8 ≤ p.toNat) (hi : p.toNat < top) (width : e.size < 2^64) (nonempty : 0 < e.size) : new p = old p := by
  have bound := List.all_eq_true.mp all e member
  simp only [inside,used,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at bound
  have endBound : (BitVec.ofNat 64 e.size).toNat ≤ (cap-e.offset).toNat := bound.2
  rw [BitVec.toNat_sub_of_le bound.1,show (BitVec.ofNat 64 e.size).toNat = e.size from Nat.mod_eq_of_lt width] at endBound
  have startBound : e.offset.toNat ≤ cap.toNat := bound.1
  have pointer : (BitVec.ofNat 64 out).toNat = out := Nat.mod_eq_of_lt (by omega)
  have addr : (BitVec.ofNat 64 out + e.offset).toNat = out+e.offset.toNat := by
    rw [BitVec.toNat_add_of_lt (by rw [pointer]; omega),pointer]
  apply write; rw [addr]; omega
