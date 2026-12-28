import DataGoalTerm

/-! Arithmetic of the two encodings in Norito's payload writer. -/
namespace Makoto.S1.Raw.Full.Goal.DigitLaw
set_option autoImplicit false
set_option maxHeartbeats 1000000

def byte (s : Image) (a : Int) := nth (.int 0) s.children a

def digits (s : Image) (r m : Int) : Nat → Int → Int → Prop
  | 0,_,_ => True
  | n+1,a,v => byte s a = .int (m + v % r) ∧ digits s r m n (a+1) (v/r)

def little (s : Image) : Nat → Int → Int
  | 0,_ => 0
  | n+1,a => (byte s a).num + 256 * little s n (a+1)

def write (s : Image) (a : Int) (v : Image) : Image := .node .list (replace s.children a v)

variable {s : Image} {r m v a : Int} {n : Nat}

theorem extend (radix : 0 ≤ r) (start : 0 ≤ a) (space : a + n < (s.children.length : Int))
    (already : digits s r m n a v) :
    digits (write s (a+n) (.int (m + v / r^n % r))) r m (n+1) a v := by
  induction n generalizing a v with
  | zero =>
    simp only [digits,Int.natCast_zero,Int.add_zero,Int.pow_zero,Int.ediv_one,and_true]
    have lt : a.toNat < s.children.length := by omega
    simp [byte,write,nth,replace,start,List.getElem?_set_self lt]
  | succ n ih =>
    rw [digits] at already ⊢
    refine ⟨?_,?_⟩
    · have ne : (a + ((n+1 : Nat) : Int)).toNat ≠ a.toNat := by omega
      have pos : 0 ≤ a + ((n+1 : Nat) : Int) := by omega
      rw [← already.1]
      simp only [byte,write,nth,replace,start,pos,if_true,Image.childrenNode,List.getElem?_set_ne ne]
    · have next := ih (a := a+1) (v := v/r) (by omega) (by omega) already.2
      rw [Int.ediv_ediv_of_nonneg radix,← Int.pow_succ',show a + 1 + n = a + ((n+1 : Nat) : Int) by omega] at next
      exact next

theorem readBack (nonneg : 0 ≤ v) (size : v < 256^n)
    (written : digits s 256 0 n a v) : little s n a = v := by
  induction n generalizing a v with
  | zero => simp only [little]; simp only [Int.pow_zero] at size; omega
  | succ n ih =>
    rw [Int.pow_succ] at size
    rw [digits] at written
    rw [little,written.1,Image.numInt,Int.zero_add,
      ih (Int.ediv_nonneg nonneg (by decide)) (Int.ediv_lt_of_lt_mul (by decide) size) written.2]
    exact Int.emod_add_mul_ediv v 256

theorem lowSeven (v : Int) : bitwise .band 64 false v 127 = v % 128 := by
  change ((BitVec.ofInt 64 v &&& BitVec.ofInt 64 127).toNat : Int) = _
  rw [BitVec.toNat_and,BitVec.toNat_ofInt]
  change (((v % ↑(2^64 : Nat)).toNat &&& (2^7-1) : Nat) : Int) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have lo : 0 ≤ v % ↑(2^64 : Nat) := Int.emod_nonneg _ (by decide)
  change (((v % ↑(2^64 : Nat)).toNat % (128 : Int).toNat : Nat) : Int) = _
  rw [← Int.toNat_emod lo (by decide)]
  change (((v % ↑(2^64 : Nat)) % 128).toNat : Int) = _
  rw [Int.emod_emod_of_dvd v (by decide),Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]

private theorem mark : ∀ i : Fin 128, i.val ||| 128 = 128 + i.val := by decide

theorem marked (v : Int) : bitwise .bor 8 false (v % 128) 128 = 128 + v % 128 := by
  change ((BitVec.ofInt 8 (v % 128) ||| BitVec.ofInt 8 128).toNat : Int) = _
  rw [BitVec.toNat_or,BitVec.toNat_ofInt]
  have pos := Int.emod_nonneg v (show (128 : Int) ≠ 0 by decide)
  have lt := Int.emod_lt_of_pos v (show (0 : Int) < 128 by decide)
  rw [Int.emod_eq_of_lt pos (by change v % 128 < 256; omega)]
  exact (congrArg (fun n : Nat => (n : Int)) (mark ⟨(v%128).toNat,by omega⟩)).trans (by simp; omega)

end Makoto.S1.Raw.Full.Goal.DigitLaw
