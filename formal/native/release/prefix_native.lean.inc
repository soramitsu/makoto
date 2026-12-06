import PrefixContract
import PrefixAction
import PrefixImage
import Utf8Complete
set_option linter.unusedSimpArgs false
namespace Norito.Release.PrefixNative
open Norito.Release.PrefixResult Norito.Release.Utf8Pack

theorem actionLink (d b : Nat) (depth : d≤9) : observedAction d b = action d b := by
  unfold action observedAction
  repeat' first | split | rfl | omega

def addBits (old : W) (b : B) (d : Nat) := old ||| (((b.setWidth 64) &&& 127) <<< (7*d))

theorem addLink (old : W) (b : B) (d : Nat) (lo : old.toNat<128^d)
    (depth : d≤9) (top : d=9 → b.toNat=1) :
    (addBits old b d).toNat = old.toNat + (b.toNat%128)*128^d ∧ (addBits old b d).toNat<128^(d+1) := by
  let g := b.toNat%128
  have sg : g<128 := Nat.mod_lt _ (by decide)
  have below : (g*128^d) < 2^64 := by
    by_cases ninth : d=9
    · have v := top ninth;subst d;simp [g,v]
    · have p : 128^d≤128^8 := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (show g≤127 by omega) p) (by decide)
  have power : 2^(7*d)=128^d := by rw [Nat.pow_mul]
  have bitlow : b.toNat &&& (127 : Nat)=g := Nat.and_two_pow_sub_one_eq_mod _ 7
  have added : (addBits old b d).toNat = old.toNat+g*128^d := by
    simp only [addBits,BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_and,
      BitVec.toNat_setWidth_of_le (by decide : 8≤64)]
    change old.toNat ||| ((b.toNat &&& 127)*2^(7*d)%2^64) = _
    rw [bitlow,power,Nat.mod_eq_of_lt below,Nat.or_comm,Nat.mul_comm g,← power,
      ← Nat.two_pow_add_eq_or_of_lt (i:=7*d) (power ▸ lo) g]
    omega
  refine ⟨added,?_⟩
  rw [added,Nat.pow_succ]
  have prod := Nat.mul_le_mul_right (128^d) (show g≤127 by omega)
  omega

def compact (xs : List B) (d p : Nat) (acc : W) : Nat → Answer
  | 0 => none
  | n+1 =>
    let b := read xs p
    let tag := observedAction d b.toNat
    let val := addBits acc b d
    if tag=1 then some (val.toNat,p+1) else if tag=2 then compact xs (d+1) (p+1) val n else none

theorem compactLink (xs : List B) (d p : Nat) (acc : W) (n : Nat)
    (depth : d≤9) (low : acc.toNat<128^d) :
    compact xs d p acc n = machine (rd xs) d p acc.toNat n := by
  induction n generalizing d p acc with
  | zero => rfl
  | succ n ih =>
    rw [compact,machine]
    rw [actionLink _ _ depth]
    change (if action d (rd xs p)=1 then _ else if action d (rd xs p)=2 then _ else _) = _
    by_cases terminal : action d (rd xs p)=1
    · have top (h : d=9) : (read xs p).toNat=1 := by
        subst d;by_cases one : rd xs p=1
        · exact one
        · simp [action,one] at terminal
      simp only [terminal,if_true,(addLink acc (read xs p) d low depth top).1]
      rfl
    by_cases more : action d (rd xs p)=2
    · have m := (classes _ _ depth).2.mp more
      obtain ⟨sum,bound⟩ := addLink acc (read xs p) d low depth (by omega)
      simp only [terminal,if_false,more,if_true,ih _ _ _ (by omega) bound,sum]
      rfl
    · simp [terminal,more]

def fixed (xs : List B) (p : Nat) := PrefixImage.observed (read xs p) (read xs (p+1)) (read xs (p+2))
    (read xs (p+3)) (read xs (p+4)) (read xs (p+5)) (read xs (p+6)) (read xs (p+7))

theorem fixedLink (xs : List B) (p : Nat) : fixed xs p = pack xs p 8 := by
  unfold fixed
  rw [PrefixImage.releaseFixedValue]
  simp [pack,push,Nat.add_assoc]

def entry (xs : List B) (p e : Nat) (varint : Bool) : Answer :=
  if e< p ∨ xs.length<e then none else
  if varint then compact xs 0 p 0 (e-p) else if p+8≤e then some ((fixed xs p).toNat,p+8) else none

theorem entryLink (xs : List B) (p e : Nat) (mode : Bool) : entry xs p e mode=getPrefix xs p e mode := by
  unfold entry getPrefix
  by_cases fit : p≤e ∧ e≤xs.length
  · have raw := compactLink xs 0 p 0 (e-p) (by decide) (by decide)
    change compact xs 0 p 0 (e-p) = machine (rd xs) 0 p 0 (e-p) at raw
    rw [if_neg (by omega),if_pos fit,raw,fixedLink]
  · simp [fit,show e<p ∨ xs.length<e by omega]

end Norito.Release.PrefixNative
