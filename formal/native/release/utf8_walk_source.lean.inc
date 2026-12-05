import Utf8Result
import Utf8Pack
import Makoto.Utf8

namespace Norito.Release.Utf8WalkSource
open Makoto.Utf8 MakotoPkg.m_simdutf8
open Norito.Release.Utf8Result (Byte source byte count allowed)
open Norito.Release.Utf8Pack (span spanCons)

def input (xs : List Byte) (p n : Nat) : List Nat := (span xs p n).map Fin.val

private theorem head (xs : List Byte) (p n : Nat) : input xs p (n+1) = byte xs p :: input xs (p+1) n := by
  simp only [input,spanCons,List.map_cons]; rfl

private theorem empty (xs : List Byte) (p : Nat) : input xs p 0 = [] := rfl

private theorem allowedStep (xs : List Byte) (p k : Nat) :
    allowed xs p (k+1) ↔ (128 ≤ byte xs p ∧ byte xs p ≤ 191) ∧ allowed xs (p+1) k := by
  unfold allowed
  constructor
  · intro h
    exact ⟨h p (by omega) (by omega),fun j a b => h j (by omega) (by omega)⟩
  · rintro ⟨h,rest⟩ j a b
    by_cases eq : p = j
    · simpa [←eq] using h
    · exact rest j (by omega) (by omega)

private theorem continuation (xs : List Byte) (p n k : Nat) :
    scalar k 128 192 (input xs p n) ↔ k ≤ n ∧ allowed xs p k ∧
        scalar 0 128 192 (input xs (p+k) (n-k)) := by
  induction k generalizing p n with
  | zero => simp [allowed]; omega
  | succ k ih =>
    cases n with
    | zero => simp [empty,scalar]
    | succ n =>
      rw [head,scalar,allowedStep,if_neg (by omega),Nat.succ_sub_one,ih]
      rw [show p+(k+1) = p+1+k by omega,Nat.succ_sub_succ_eq_sub]
      have range : byte xs p < 192 ↔ byte xs p ≤ 191 := by omega
      simp only [range,Nat.succ_le_succ_iff]
      grind only

private theorem firstRange (b x : Nat) : lower b ≤ x ∧ x < upper b ↔
    sf_second_ok b x ∧ (128 ≤ x ∧ x ≤ 191) := by
  unfold lower upper sf_second_ok
  split <;> split <;> (repeat' split) <;> omega

private theorem multibyte (xs : List Byte) (p n b k : Nat) :
    scalar (k+1) (lower b) (upper b) (input xs p n) ↔
      k+1 ≤ n ∧ sf_second_ok b (byte xs p) ∧ allowed xs p (k+1) ∧
      scalar 0 128 192 (input xs (p+(k+1)) (n-(k+1))) := by
  cases n with
  | zero => simp [empty,scalar]
  | succ n =>
    rw [head,scalar,if_neg (by omega),Nat.succ_sub_one,continuation,allowedStep]
    rw [show p+(k+1) = p+1+k by omega,Nat.succ_sub_succ_eq_sub]
    have first := firstRange b (byte xs p)
    grind only

private theorem scalarAscii (xs : List Byte) (p n : Nat) (ascii : byte xs p < 128) :
    scalar 0 128 192 (input xs p (n+1)) ↔ scalar 0 128 192 (input xs (p+1) n) := by
  rw [head,scalar,if_pos rfl]
  have lo : lower (byte xs p) = 128 := by unfold lower; split <;> (repeat' split) <;> omega
  have hi : upper (byte xs p) = 192 := by unfold upper; split <;> (repeat' split) <;> omega
  have k : tailCount (byte xs p) = 0 := by unfold tailCount; split <;> (repeat' split) <;> omega
  simp [ascii,lo,hi,k]

private theorem scalarLead (xs : List Byte) (p n : Nat) (high : 128 ≤ byte xs p) :
    scalar 0 128 192 (input xs p (n+1)) ↔
      194 ≤ byte xs p ∧ byte xs p ≤ 244 ∧ count (byte xs p) ≤ n ∧
      sf_second_ok (byte xs p) (byte xs (p+1)) ∧ allowed xs (p+1) (count (byte xs p)) ∧
      scalar 0 128 192 (input xs (p+1+count (byte xs p)) (n-count (byte xs p))) := by
  rw [head,scalar,if_pos rfl]
  by_cases legal : 194 ≤ byte xs p ∧ byte xs p ≤ 244
  · have k : tailCount (byte xs p) = count (byte xs p) := by
      by_cases a : byte xs p < 224
      · simp [tailCount,count,a,show ¬240 ≤ byte xs p by omega,show ¬224 ≤ byte xs p by omega,
          show 192 ≤ byte xs p by omega]
      · by_cases c : byte xs p < 240
        · simp [tailCount,count,a,c,show ¬240 ≤ byte xs p by omega,show 224 ≤ byte xs p by omega]
        · simp [tailCount,count,a,c,show 240 ≤ byte xs p by omega]
    have pos : count (byte xs p) ≠ 0 := by unfold count; split <;> (repeat' split) <;> omega
    rw [k]
    cases size : count (byte xs p) with
    | zero => contradiction
    | succ k =>
      rw [multibyte]; simp [legal,show ¬byte xs p < 128 by omega]
  · omega

private theorem longWalk (xs : List Byte) (p e : Nat) (fit : p ≤ e ∧ e ≤ xs.length) (long : 16 ≤ e-p) :
    sf_walk (source xs) p e ↔ if byte xs p < 128 then sf_walk (source xs) (p+1 : Nat) e
                               else sf_scan (source xs) p e 0 := by
  rw [sf_walk.eq_def,dif_pos ⟨Utf8Pack.bounded _,by rw [Utf8Result.sourceLen]; omega⟩,dif_neg (by omega)]
  dsimp only
  rw [Utf8Result.get,show (p : Int)+1 = ((p+1 : Nat) : Int) by omega]
  by_cases ascii : byte xs p < 128
  · rw [if_pos ascii,dif_pos (by omega)]
  · rw [if_neg ascii,dif_neg (by omega),dif_pos (by omega)]

/-- The signed walk and scalar UTF-8 language agree for spans of arbitrary length
    once the long scan has been proved on that same input. -/
theorem walk (xs : List Byte)
    (scan : ∀ p e : Nat, p ≤ e → e ≤ xs.length →
      (sf_scan (source xs) p e 0 ↔ scalar 0 128 192 (input xs p (e-p))))
    (p e : Nat) (fit : p ≤ e ∧ e ≤ xs.length) :
    sf_walk (source xs) p e ↔ scalar 0 128 192 (input xs p (e-p)) := by
  generalize size : e-p = n
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    cases n with
    | zero =>
      have eq : p=e := by omega
      rw [Utf8Result.shortWalk xs p e fit (by omega),if_pos eq,empty]; simp [scalar]
    | succ n =>
      have nextFit : p+1 ≤ e ∧ e ≤ xs.length := by omega
      by_cases ascii : byte xs p < 128
      · rw [scalarAscii xs p n ascii]
        have next := ih n (by omega) (p+1) nextFit (by omega)
        by_cases short : e-p < 16
        · rwa [Utf8Result.shortWalk _ _ _ fit short,if_neg (by omega),if_pos ascii]
        · rwa [longWalk _ _ _ fit (by omega),if_pos ascii]
      · by_cases short : e-p < 16
        · rw [Utf8Result.shortWalk _ _ _ fit short,if_neg (by omega),if_neg ascii,scalarLead _ _ _ (by omega)]
          by_cases room : count (byte xs p) ≤ n
          · have afterFit : p+1+count (byte xs p) ≤ e ∧ e ≤ xs.length := by omega
            rw [ih (n-count (byte xs p)) (by omega) (p+1+count (byte xs p)) afterFit (by omega)]
            simp [room,afterFit.1]
          · have past : ¬ p+1+count (byte xs p) ≤ e := by omega
            simp [room,past]
        · rw [longWalk _ _ _ fit (by omega),if_neg ascii,scan _ _ fit.1 fit.2,size]
end Norito.Release.Utf8WalkSource
