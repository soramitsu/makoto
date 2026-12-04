import Makoto.Proof.Word
import audit.NativeProof.GroundSource

namespace NativeProof.GroundWord
open GroundSource

def prelude (op : BitOp) (w : Nat) (signed : Bool) (a b : Int) : Int :=
  match op with
  | .band => Makoto.band w signed a b | .bor => Makoto.bor w signed a b | .bxor => Makoto.bxor w signed a b

private theorem narrow (w : Nat) (x : Int) (bound : w≤128) :
    (BitVec.ofInt 128 x).setWidth w=BitVec.ofInt w x := by
  apply BitVec.eq_of_toNat_eq
  have dvd : ((2^w : Nat) : Int) ∣ ((2^128 : Nat) : Int) := Int.ofNat_dvd.mpr (Nat.pow_dvd_pow _ bound)
  have pos : (0:Int)<((2^128 : Nat) : Int) := by decide
  have ew := Int.emod_nonneg x (show ((2^128 : Nat) : Int)≠0 by omega)
  have ep : (0:Int)<((2^w : Nat) : Int) := Int.ofNat_lt.mpr (Nat.two_pow_pos _)
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofInt,BitVec.toNat_ofInt]
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod,Int.toNat_of_nonneg ew,Int.toNat_of_nonneg (Int.emod_nonneg x (by omega)),
      Int.emod_emod_of_dvd x dvd]

private def vector (op : BitOp) (x y : BitVec w) : BitVec w :=
  match op with | .band => x &&& y | .bor => x ||| y | .bxor => x ^^^ y

private theorem mask_low (op : BitOp) (w : Nat) (a b : Int) (bound : w ≤ 128) :
    masked op w a b = (vector op (BitVec.ofInt w a) (BitVec.ofInt w b)).toNat := by
  let full := vector op (BitVec.ofInt 128 a) (BitVec.ofInt 128 b)
  have mask : masked op w a b = (full.setWidth w).toNat := by
    cases op <;> simp only [masked,raw,full,vector,BitVec.toNat_setWidth,BitVec.toNat_and,BitVec.toNat_or,BitVec.toNat_xor,Nat.and_two_pow_sub_one_eq_mod]
  rw [mask]
  cases op <;> simp [full,vector,narrow w _ bound]

private theorem decode (w : Nat) (signed : Bool) (bits : BitVec w) :
    signedResult w signed bits.toNat = Makoto.ofBits signed bits := by
  cases signed with
  | false => simp [signedResult,Makoto.ofBits]
  | true =>
    cases w with
    | zero =>
      have v : bits.toNat=0 := by have := bits.isLt; simp at this; omega
      simp [signedResult,Makoto.ofBits,BitVec.toInt_eq_toNat_cond,v]
    | succ w =>
      have p : 0<(2:Nat)^w := Nat.two_pow_pos _
      simp [signedResult,Makoto.ofBits,BitVec.toInt_eq_toNat_cond,Nat.pow_succ]
      split <;> split <;> omega

theorem word (op : BitOp) (w : Nat) (s : Bool) (a b : Int) (bound : w ≤ wordLimit) :
    wordEval op w s a b=some (prelude op w s a b) := by
  rw [wordEval,if_pos bound,mask_low _ _ _ _ (by change w ≤ 64 at bound; omega),decode]
  cases op <;> rfl

theorem range (op : BitOp) (w : Nat) (s : Bool) (a b v : Int) (ok : wordEval op w s a b=some v) :
    Makoto.Word.InRange w s v := by
  by_cases bound : w≤wordLimit
  · rw [word _ _ _ _ _ bound] at ok
    cases ok
    cases op <;> apply Makoto.Word.ofBits_range
  · simp [wordEval,bound] at ok

end NativeProof.GroundWord
