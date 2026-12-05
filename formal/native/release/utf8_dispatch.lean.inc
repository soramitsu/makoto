import Utf8Vector
import Utf8Result
set_option linter.unusedSimpArgs false
noncomputable section
open Classical
namespace Norito.Release.Utf8Dispatch
open Makoto.Utf8 Norito.Utf8Machine Norito.Release.Utf8Pack Norito.Release.Utf8Result
open MakotoPkg.m_simdutf8

def ascii (xs : List (BitVec 8)) (p : Nat) : Prop :=
  Utf8Vector.max64 (fun i => (read xs (p+i)).toNat)<128

theorem asciiMembers (xs : List (BitVec 8)) (p : Nat) (clear : ascii xs p) :
    ∀ b ∈ span xs p 64, b.val<128 := by
  have bytes := Utf8Vector.max64Clear _ |>.mp clear
  simpa [span] using bytes

/-- After the span guards, an ASCII maximum with bit 7 clear advances by 64.
    The fallthrough tests 16 before selecting the scalar or vector entry. -/
inductive Run (xs : List (BitVec 8)) : Nat → Nat → Bool → Prop where
  | invalid (p e : Nat) (bad : e<p ∨ xs.length<e) : Run xs p e false
  | short (p e : Nat) (fit : p≤e ∧ e≤xs.length) (lt : e-p<16) :
      Run xs p e (walk (byte xs) e (e-p) p)
  | skip (p e : Nat) (fit : p+64≤e ∧ e≤xs.length) (clear : ascii xs p)
      (next : Run xs (p+64) e v) : Run xs p e v
  | vector (p e : Nat) (fit : p+16≤e ∧ e≤xs.length) (stop : e-p<64 ∨ ¬ascii xs p)
      (native : Utf8Vector.Run initial (List.replicate 16 0) (span xs p (e-p)) v) : Run xs p e v

theorem total (xs : List (BitVec 8)) (p e : Nat) : ∃ v, Run xs p e v := by
  induction n : e-p using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases fit : p≤e ∧ e≤xs.length
    · by_cases short : e-p<16
      · exact ⟨_,.short _ _ fit short⟩
      · by_cases skip : p+64≤e ∧ ascii xs p
        · obtain ⟨v,next⟩ := ih (e-(p+64)) (by omega) (p+64) rfl
          exact ⟨v,.skip _ _ ⟨skip.1,fit.2⟩ skip.2 next⟩
        · obtain ⟨v,run⟩ := Utf8Vector.existsRun initial (List.replicate 16 0) (span xs p (e-p))
          have mode : e-p<64 ∨ ¬ascii xs p := by
            by_cases enough : p+64≤e
            · exact Or.inr (fun clear => skip ⟨enough,clear⟩)
            · exact Or.inl (by omega)
          exact ⟨v,.vector _ _ (by omega) mode run⟩
    · exact ⟨false,.invalid _ _ (by omega)⟩

abbrev SourceLanguage (xs : List (BitVec 8)) := ∀ p e : Nat, p≤e → e≤xs.length →
  (sf_walk (Utf8Pack.source xs) p e ↔ scalar 0 128 192 ((span xs p (e-p)).map Fin.val))

theorem returned {xs p e v} (run : Run xs p e v) (signed : SourceLanguage xs) :
    v=true ↔ sf_accepts (Utf8Pack.source xs) p e := by
  induction run with
  | invalid p e bad =>
    simp only [sf_accepts,len,Bool.false_eq_true,false_iff]
    omega
  | short p e fit lt =>
    rw [scalarReturn xs p e (e-p) fit lt (by omega)]
    simp [sf_accepts,len,fit.1,fit.2]
    rfl
  | vector p e fit _ native =>
    rw [Utf8Vector.language _ native]
    simp only [sf_accepts,len,signed p e (by omega) fit.2]
    simp [show p≤e by omega,fit.2]
  | skip p e fit clear _ ih =>
    rw [ih]
    have old := signed p e (by omega) fit.2
    have after := signed (p+64) e fit.1 fit.2
    have chunks : span xs p (e-p) = span xs p 64 ++ span xs (p+64) (e-(p+64)) := by
      conv => lhs;rw [show e-p=64+(e-(p+64)) by omega]
      rw [spanAdd]
    rw [chunks,List.map_append,Norito.Utf8Machine.ascii_prefix _ _ (by simpa using asciiMembers xs p clear)] at old
    simp only [sf_accepts,len,old,after]
    simp [show p≤e by omega,fit.1,fit.2] <;> omega

/-- The caller owns this read-only byte slice, with 64-bit start/end registers.
  Projecting W0 preserves the exact 0/1 returned by the payload tail. -/
theorem register {xs : List (BitVec 8)} (p e : BitVec 64) {v : Bool} (run : Run xs p.toNat e.toNat v)
    (signed : SourceLanguage xs) :
    (if v then (1 : BitVec 32) else 0) =
      (if sf_accepts (Utf8Pack.source xs) p.toNat e.toNat then 1 else 0) := by
  have eq := returned run signed
  split <;> split <;> simp_all
end Norito.Release.Utf8Dispatch
