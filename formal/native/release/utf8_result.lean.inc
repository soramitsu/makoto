import Utf8ScalarRows
import Makoto.Proof.Seq
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
namespace Norito.Release.Utf8Result
open MakotoPkg.m_simdutf8

abbrev Byte := BitVec 8
def source (xs : List Byte) : List Int := xs.map fun b => (b.toNat : Int)
def byte (xs : List Byte) (i : Nat) := (xs.getD i 0).toNat

theorem get (xs : List Byte) (i : Nat) : Makoto.Seq.get (source xs) (i : Int) = (byte xs i : Int) := by
  by_cases h : i < xs.length <;> simp [Makoto.Seq.get, source, byte, List.getD_eq_getElem?_getD, h]

theorem sourceLen (xs : List Byte) : Makoto.Seq.len (source xs) = (xs.length : Int) := by simp [source,Makoto.Seq.len]

private theorem byteLt (xs : List Byte) (i : Nat) : byte xs i < 256 := (xs.getD i 0).isLt

private theorem bounded (xs : List Byte) :
    ∀ j : Int, 0 ≤ j → j < Makoto.Seq.len (source xs) →
    0 ≤ Makoto.Seq.get (source xs) j ∧ Makoto.Seq.get (source xs) j ≤ 255 := by
  intro j lo _
  rw [← Int.toNat_of_nonneg lo,get]
  have := byteLt xs j.toNat
  omega

def count (b : Nat) := if b < 224 then 1 else if b < 240 then 2 else 3

private theorem positive (b : Nat) : 0 < count b ∧ count b ≤ 3 := by
  unfold count
  by_cases a : b<224 <;> by_cases c : b<240 <;> simp [a,c]

theorem leadRow (n b : Nat) (hn : 0 < n ∧ n < 16) :
    lead n b = (if b < 128 then 0 else if 194 ≤ b ∧ b ≤ 244 ∧ count b < n then count b else 4) := by
  unfold lead count
  repeat' first | split | rfl | omega

theorem secondRow (b c : Nat) (lo : 194 ≤ b) (hi : b ≤ 244) :
    second b c = true ↔ sf_second_ok b c := by
  unfold second sf_second_ok
  repeat' split
  all_goals simp_all <;> omega

theorem contRow (b : Nat) : cont b = true ↔ 128 ≤ b ∧ b ≤ 191 := by
  unfold cont
  repeat' split
  all_goals simp_all <;> omega

def tails (read : Nat → Nat) (pos : Nat) : Nat → Bool
  | 0 => true
  | n+1 => cont (read pos) && tails read (pos+1) n

private theorem tailsIff (read : Nat → Nat) (pos n : Nat) :
    tails read pos n = true ↔ ∀ j, pos ≤ j → j < pos+n → 128 ≤ read j ∧ read j ≤ 191 := by
  induction n generalizing pos with
  | zero => simp [tails];omega
  | succ n ih =>
    simp only [tails,Bool.and_eq_true,contRow,ih]
    constructor
    · rintro ⟨first,rest⟩ j lo hi
      by_cases atPos : j = pos
      · simpa [atPos] using first
      · exact rest j (by omega) (by omega)
    · intro h
      exact ⟨h pos (by omega) (by omega),fun j lo hi => h j (by omega) (by omega)⟩

def allowed (xs : List Byte) (pos n : Nat) : Prop :=
  ∀ j, pos ≤ j → j < pos+n → 128 ≤ byte xs j ∧ byte xs j ≤ 191

private theorem allowedSource (xs : List Byte) (p n : Nat) :
    (∀ i : Int, ((p : Int) ≤ i ∧ i < ((p+n : Nat) : Int)) →
      128 ≤ Makoto.Seq.get (source xs) i ∧ Makoto.Seq.get (source xs) i ≤ 191) ↔ allowed xs p n := by
  constructor
  · intro h j lo hi
    have v := h (j : Int) (by omega)
    rw [get] at v; omega
  · intro h i bound
    have lo : 0 ≤ i := by omega
    rw [← Int.toNat_of_nonneg lo,get]
    have v := h i.toNat (by omega) (by omega)
    omega

private theorem propGate (p q : Prop) [Decidable p] : (if p then q else False) ↔ p ∧ q := by by_cases h:p <;> simp [h]
private theorem propRange (p q : Prop) [Decidable p] : (if p then q else True) ↔ (p → q) := by by_cases h:p <;> simp [h]
private theorem propFalse (p q : Prop) [Decidable p] : (if p then False else q) ↔ ¬p ∧ q := by by_cases h:p <;> simp [h]
private theorem propOr (p q : Prop) [Decidable p] : (if p then True else q) ↔ p ∨ q := by by_cases h:p <;> simp [h]

theorem shortWalk (xs : List Byte) (p e : Nat) (fit : p ≤ e ∧ e ≤ xs.length) (short : e-p < 16) :
    sf_walk (source xs) p e ↔
    (if p=e then True else if byte xs p < 128 then sf_walk (source xs) (p+1 : Nat) e else
      194 ≤ byte xs p ∧ byte xs p ≤ 244 ∧
      p+1+count (byte xs p) ≤ e ∧ sf_second_ok (byte xs p) (byte xs (p+1)) ∧
      allowed xs (p+1) (count (byte xs p)) ∧ sf_walk (source xs) (p+1+count (byte xs p) : Nat) e) := by
  rw [sf_walk.eq_def,dif_pos ⟨bounded _,by rw [sourceLen];omega⟩]
  have equal : ((p : Int) = e) ↔ p=e := by omega
  by_cases endHere : p=e
  · simp [endHere]
  rw [dif_neg (by omega)]
  dsimp only
  rw [get]
  have next : (p : Int)+1 = ((p+1 : Nat) : Int) := by omega
  by_cases ascii : byte xs p < 128
  · rw [dif_pos (by omega),if_neg endHere,if_pos ascii,next]
  have trail : sf_trailing (byte xs p) = (count (byte xs p) : Int) := by
    simp only [sf_trailing,count]
    repeat' first | split | omega
  have ht := positive (byte xs p)
  have stop : (p : Int)+1+(count (byte xs p) : Int) = ((p+1+count (byte xs p) : Nat) : Int) := by omega
  rw [dif_neg (by omega),dif_neg (by omega),if_neg endHere,if_neg ascii]
  simp only [dite_eq_ite,propGate,propRange,propOr,propFalse,get,trail,stop,next]
  rw [← allowedSource]
  simp only [Int.natCast_add,Int.cast_ofNat_Int] at *
  grind

/-- The fuel is a bound on lead-byte visits. A non-ASCII lead advances only after its
    second-byte guard and all of its continuation transitions returned to the outer loop. -/
def walk (read : Nat → Nat) (e : Nat) : Nat → Nat → Bool
  | 0, p => decide (p=e)
  | fuel+1, p =>
    if p=e then true else
    let b := read p
    let k := lead (e-p) b
    if k=0 then walk read e fuel (p+1) else if k=4 then false else
      second b (read (p+1)) && tails read (p+1) k && walk read e fuel (p+1+k)

theorem scalarReturn (xs : List Byte) (p e fuel : Nat) (fit : p ≤ e ∧ e ≤ xs.length)
    (short : e-p < 16) (enough : e-p ≤ fuel) :
    walk (byte xs) e fuel p = true ↔ sf_walk (source xs) p e := by
  induction fuel generalizing p with
  | zero =>
    have eq : p=e := by omega
    rw [shortWalk _ _ _ fit short];simp [walk,eq]
  | succ fuel ih =>
    rw [shortWalk _ _ _ fit short,walk]
    by_cases eq : p=e
    · simp [eq]
    rw [if_neg eq,if_neg eq]
    dsimp only
    rw [leadRow (e-p) (byte xs p) (by omega)]
    by_cases ascii : byte xs p < 128
    · simp [ascii,ih (p+1) (by omega) (by omega) (by omega)]
    have hk := positive (byte xs p)
    by_cases ok : 194 ≤ byte xs p ∧ byte xs p ≤ 244 ∧ count (byte xs p) < e-p
    · rw [if_neg ascii,if_neg ascii,if_pos ok]
      rw [if_neg (show count (byte xs p) ≠ 0 by omega),
        if_neg (show count (byte xs p) ≠ 4 by omega)]
      simp only [Bool.and_eq_true,secondRow _ _ ok.1 ok.2.1,tailsIff,
        ih (p+1+count (byte xs p)) (by omega) (by omega) (by omega),allowed]
      simp only [ok.1,ok.2.1,true_and,show p+1+count (byte xs p) ≤ e by omega]
      grind only
    · simp [ascii,ok];omega

def observed (read : Nat → Nat) (cap p e : Nat) : Bool :=
  decide (p ≤ e ∧ e ≤ cap) && walk read e (e-p) p

theorem returned (xs : List Byte) (p e : Nat)
    (domain : p ≤ e → e ≤ xs.length → e-p < 16) :
    observed (byte xs) xs.length p e = true ↔ sf_accepts (source xs) p e := by
  simp only [observed,Bool.and_eq_true,decide_eq_true_eq,sf_accepts,sourceLen]
  by_cases fit : p ≤ e ∧ e ≤ xs.length
  · rw [scalarReturn xs p e (e-p) fit (domain fit.1 fit.2) (by omega)];simp [fit.1,fit.2]
  · simp [fit]
end Norito.Release.Utf8Result
