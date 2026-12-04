import audit.NativeProof.Radix
import audit.NativeProof.FrameFootprint
import Makoto.Proof.Word
import MakotoPkg.Defs
import Lean

namespace NativeProof.GeneratedRadix
open Makoto.Seq NativeProof.Radix MakotoPkg.m_payload
open NativeProof.FrameFootprint (Domain)

/-- Match both source-level guards, including the complete byte-domain
predicate, and the exact continuation marker, cursor and quotient. -/
theorem encoding_equation (s : List Int) (i v : Int) :
    sf_var_bytes s i v ↔ (Domain s 0 255 ∧ 0 ≤ v) ∧ (0 ≤ i ∧ i < len s) ∧
      (if v < 128 then get s i = v else get s i = 128+v%128 ∧ sf_var_bytes s (i+1) (v/128)) := by
  classical
  rw [sf_var_bytes.eq_1]
  by_cases domain : Domain s 0 255 ∧ 0 ≤ v <;>
    by_cases il : 0 ≤ i <;> by_cases ih : i < len s <;>
    by_cases small : v < 128 <;> by_cases digit : get s i = 128+v%128 <;>
    unfold Domain at * <;> simp [domain,il,ih,small,digit]

theorem width_equation (v : Int) (lo : 0 ≤ v) :
    sf_groups v = if v < 128 then 1 else 1+sf_groups (v/128) := by
  rw [sf_groups.eq_1]
  simp [lo]

theorem power_equation (r : Int) (positive : 0 < r) (k : Nat) :
    sf_capacity r k = r^k := by
  induction k with
  | zero => rw [sf_capacity.eq_1]; simp [positive]
  | succ k ih =>
    rw [sf_capacity.eq_1]
    simp [positive,Int.pow_succ',ih,show 0 ≤ (k:Int)+1 by omega,show (k:Int)+1 ≠ 0 by omega]

theorem digits_equation (s : List Int) (i k r marker v : Int) :
    sf_digits s i k r marker v ↔
      (Domain s 0 255 ∧ (((0 < r ∧ 0 ≤ k) ∧ 0 ≤ i) ∧ i+k ≤ len s)) ∧
      (if k = 0 then True else get s i = marker+v%r ∧ sf_digits s (i+1) (k-1) r marker (v/r)) := by
  classical
  rw [sf_digits.eq_1]
  by_cases domain : Domain s 0 255 ∧ (((0 < r ∧ 0 ≤ k) ∧ 0 ≤ i) ∧ i+k ≤ len s) <;>
    by_cases zero : k = 0 <;> by_cases digit : get s i = marker+v%r <;>
    unfold Domain at * <;> simp [domain,zero,digit]

theorem digits_observed (s : List Int) (i r marker v : Int) (k : Nat)
    (encoded : sf_digits s i k r marker v) : Marked r marker (get s) i v k := by
  induction k generalizing i v with
  | zero => exact .nil
  | succ k ih =>
    have facts := (digits_equation ..).mp encoded
    have h := facts.2
    simp [show (k:Int)+1 ≠ 0 by omega] at h
    exact .cons h.1 (ih (i+1) (v/r) h.2)

/-- Semantic correspondence between the shortest-word relation and both
actual generated recursive declarations, from any successful byte encoding. -/
theorem source_word (s : List Int) (i v : Int) (encoded : sf_var_bytes s i v) :
    ∃ n : Nat, sf_groups v = n ∧ Word 128 (get s) i v n := by
  generalize h : v.toNat = fuel
  induction fuel using Nat.strongRecOn generalizing i v with
  | ind fuel ih =>
    obtain ⟨⟨_,low⟩,_,step⟩ := (encoding_equation ..).mp encoded
    by_cases small : v < 128
    · exact ⟨1,by simp [width_equation v low,small], .last low small (by simpa [small] using step)⟩
    · simp only [small,if_false] at step
      have smaller : (v/128).toNat < fuel := by omega
      obtain ⟨n,w,rest⟩ := ih _ smaller (i+1) (v/128) step.2 rfl
      exact ⟨n+1,by rw [width_equation v low]; simp [small,w,Int.add_comm], .more (by omega) step.1 rest⟩

/-- Conversely a shortest word within the regenerated source guards gives
the encoded predicate and exactly the corresponding source width. -/
theorem word_source (s : List Int) (i v : Int) (n : Nat) (word : Word 128 (get s) i v n)
    (bytes : Domain s 0 255) (lo : 0 ≤ i) (bound : i+n ≤ len s) :
    sf_var_bytes s i v ∧ sf_groups v = n := by
  induction word with
  | @last i v nonneg small digit =>
    have pos : i < len s := by omega
    exact ⟨(encoding_equation ..).mpr ⟨⟨bytes,nonneg⟩,⟨lo,pos⟩,by simpa [small] using digit⟩,
      by simp [width_equation v nonneg,small]⟩
  | @more i v n large digit tail ih =>
    obtain ⟨enc,width⟩ := ih (by omega) (by omega)
    have low : 0 ≤ v := by omega
    have small : ¬ v < 128 := by omega
    have pos : i < len s := by omega
    exact ⟨(encoding_equation ..).mpr ⟨⟨bytes,low⟩,⟨lo,pos⟩,by simpa [small] using And.intro digit enc⟩,
      by rw [width_equation v low]; simp [small,width,Int.add_comm]⟩

theorem observed_digits (s : List Int) (i k v low marker : Int)
    (encoded : sf_var_bytes s i v) (marks : sf_digits s i k 128 marker low) (hm : 128 ≤ marker) :
    k < sf_groups v ∧ (0 < k → 0 < get s (i+k)) ∧
      (0 < k → v < 2 * 128^k.toNat → get s (i+k) = 1) := by
  have pos := ((digits_equation ..).mp marks).1.2.1.1.2
  have nat : (k.toNat : Int) = k := by omega
  obtain ⟨n,width,word⟩ := source_word _ _ _ encoded
  obtain ⟨h₁,h₂,h₃⟩ := observed (by decide) hm word
    (digits_observed _ _ _ _ _ k.toNat (by simpa only [nat] using marks))
  exact ⟨by omega,fun h => by simpa only [nat] using h₂ (by omega),
    fun h hv => by simpa only [nat] using h₃ (by omega) hv⟩

theorem var_unique (s : List Int) (i x y : Int)
    (hx : sf_var_bytes s i x) (hy : sf_var_bytes s i y) : x = y := by
  apply Derivation.radix_unique 128 (by decide) (get s) (sf_var_bytes s) _ i x y hx hy
  intro j v enc
  have facts := (encoding_equation ..).mp enc
  exact ⟨facts.1.2,facts.2.2⟩

theorem prefix_unique (s : List Int) (i e f x y : Int) (compact : Bool)
    (hx : sf_prefix s i e compact x) (hy : sf_prefix s i f compact y) : e = f ∧ x = y := by
  apply Derivation.prefix_unique compact i 8 sf_groups (sf_var_bytes s i) (sf_le_value s i 8)
    (var_unique s i) (fun j v => sf_prefix s i j compact v) _ e f x y hx hy
  intro j v enc
  exact enc.2

/-- A final in-range write preserves all its previously marked digits. The
declaration domain must hold on the resulting entire sequence. -/
theorem write_final (s : List Int) (i v : Int) (k : Nat)
    (marks : sf_digits s i k 128 128 v) (nonneg : 0 ≤ v)
    (last : v / sf_capacity 128 k < 128) (minimal : 0 < k → 0 < v / sf_capacity 128 k)
    (within : i+k < len s)
    (bytes : Domain (update s (i+k) (v / sf_capacity 128 k)) 0 255) :
    sf_var_bytes (update s (i+k) (v / sf_capacity 128 k)) i v ∧ sf_groups v = k+1 := by
  let d := v / sf_capacity 128 k
  let t := update s (i+k) d
  have clean : ∀ j : Nat, j < k → get s (i+j) = get t (i+j) := by
    intro j hj
    exact (get_update_miss s d (by omega : i+(k:Int) ≠ i+j)).symm
  have marked := marked_congr (digits_observed _ _ _ _ _ k marks) clean
  have lo := ((digits_equation ..).mp marks).1.2.1.2
  have hp := power_equation 128 (by decide) k
  have final : get t (i+k) = v/128^k := by
    rw [← hp]
    exact get_update_hit s d (by omega) within
  have word := complete (by decide) marked nonneg final (by rwa [← hp]) (by rwa [← hp])
  have lenEq : len t = len s := len_update s (i+k) d
  simpa only [Int.natCast_add,Int.natCast_one] using word_source t i v (k+1) word bytes lo (by omega)

theorem decimal_digit (s : List Int) (i v marker : Int) (k j : Nat) (inside : j < k)
    (digits : sf_digits s i k 10 marker v) :
    get s (i+j) = marker + (v / 10^j) % 10 := by
  exact marked_at (by decide) (digits_observed _ _ _ _ _ k digits) j inside

def packed (s : List Int) (i low : Int) (k w m : Nat) :=
  Makoto.bor w false low
    (Makoto.band m false (get s (i+k)) 127 * Makoto.pow2 ((k:Int)*7))

/-- Read a shortest word by combining its low digits with the terminal
byte using the exact unsigned mask, shift and bitwise OR from the prelude. -/
theorem read_final (s : List Int) (i low : Int) (k w m : Nat)
    (digits : sf_digits s i k 128 128 low)
    (within : i+k < len s) (nonneg : 0 ≤ low) (fits : low < sf_capacity 128 k)
    (byteLow : 0 ≤ get s (i+k)) (byteHigh : get s (i+k) < 128)
    (minimal : (k:Int)*7 ≠ 0 → Makoto.band m false (get s (i+k)) 127 ≠ 0)
    (shiftWidth : (k:Int)*7 ≤ w) (maskWidth : 7 ≤ m)
    (productFits : Makoto.band m false (get s (i+k)) 127 * Makoto.pow2 ((k:Int)*7) < 2^w) :
    sf_var_bytes s i (packed s i low k w m) ∧ sf_groups (packed s i low k w m) = k+1 := by
  let byte := get s (i+k)
  have mask : Makoto.band m false byte 127 = byte := by
    rw [show (127:Int) = 2^7-1 by decide, Makoto.Word.band_low_mask _ _ _ maskWidth]
    exact Int.emod_eq_of_lt byteLow byteHigh
  have pow : (2:Int)^(k*7) = 128^k := by rw [Nat.mul_comm,Int.pow_mul]; rfl
  have shift : Makoto.pow2 ((k:Int)*7) = 128^k := by
    rw [show (k:Int)*7 = (↑(k*7):Int) by simp, Makoto.Word.pow2_ofNat, pow]
  have power := power_equation 128 (by decide) k
  rw [power] at fits
  change Makoto.band m false byte 127 * _ < _ at productFits
  rw [mask,shift] at productFits
  have shiftFits : 2^(k*7) ≤ (2:Int)^w :=
    Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have fields : packed s i low k w m = low + byte*128^k := by
    unfold packed
    change Makoto.bor w false low (Makoto.band m false byte 127 * _) = _
    rw [mask,shift,← pow,Makoto.Word.bor_comm]
    rw [Makoto.Word.bor_shifted_fields _ _ _ _ nonneg (by omega) (by omega) byteLow (by rwa [pow])]
    exact Int.add_comm _ _
  let q : Int := 128^k
  have qp : (0:Int) < q := Int.pow_pos (by decide : (0:Int) < 128)
  have val : 0 ≤ low + byte*q := Int.add_nonneg nonneg (Int.mul_nonneg byteLow (by omega))
  have quotient : (low + byte*q)/q = byte := by
    rw [Int.add_mul_ediv_right _ _ (by omega),Int.ediv_eq_zero_of_lt nonneg fits]
    simp
  have h := (digits_equation ..).mp digits
  have marks := add_aligned (by decide) (digits_observed _ _ _ _ _ k digits) byte
  have last : (low + byte*q)/q < 128 := by rw [quotient]; exact byteHigh
  have necessary (hk : 0 < k) : 0 < (low + byte*q)/q := by
    rw [quotient]
    have notzero := minimal (by omega)
    change Makoto.band m false byte 127 ≠ 0 at notzero
    rw [mask] at notzero
    change 0 ≤ byte at byteLow
    omega
  have word := complete (by decide) marks val quotient.symm last necessary
  rw [fields]
  simpa only [Int.natCast_add, Int.natCast_one] using
    word_source s i _ (k+1) word h.1.1 h.1.2.1.2 (by omega)

theorem fixed_equation (s : List Int) (i n : Int) (domain : Domain s 0 255)
    (il : 0 ≤ i) (nonneg : 0 ≤ n) (bound : i+n ≤ len s) :
    sf_le_value s i n = if n = 0 then 0 else get s i + 256 * sf_le_value s (i+1) (n-1) := by
  have h : Domain s 0 255 ∧ ((0 ≤ i ∧ 0 ≤ n) ∧ i+n ≤ len s) := ⟨domain,⟨il,nonneg⟩,bound⟩
  unfold Domain at h
  rw [sf_le_value.eq_1, dif_pos h]
  split <;> simp_all

/-- The fixed little-endian source recurrence reads exactly its specified
window when the complete byte-domain and range guards hold. -/
theorem fixed_window (s t : List Int) (i : Int) (n : Nat)
    (ds : Domain s 0 255) (dt : Domain t 0 255) (il : 0 ≤ i)
    (bs : i+n ≤ len s) (bt : i+n ≤ len t)
    (agree : ∀ j : Nat, j < n → get s (i+j) = get t (i+j)) :
    sf_le_value s i n = sf_le_value t i n := by
  induction n generalizing i with
  | zero =>
    rw [fixed_equation s _ _ ds il (by omega) bs, fixed_equation t _ _ dt il (by omega) bt]
    simp
  | succ n ih =>
    have shifted : ∀ j : Nat, j < n → get s ((i+1)+j) = get t ((i+1)+j) := by
      intro j hj
      simpa [Int.add_assoc,Int.add_comm (1:Int) _] using agree (j+1) (by omega)
    have tail := ih (i+1) (by omega) (by omega) (by omega) shifted
    have head := agree 0 (by omega)
    simp at head
    rw [fixed_equation s _ _ ds il (by omega) bs, fixed_equation t _ _ dt il (by omega) bt]
    simp [show (n:Int)+1 ≠ 0 by omega,tail,head]

/-- A true prefix in either mode is preserved by changes outside its
half-open source interval. The endpoints can be arbitrary integer values. -/
theorem prefix_window (s t : List Int) (i end_ v : Int) (compact : Bool)
    (ds : Domain s 0 255) (dt : Domain t 0 255) (length : len s = len t)
    (agree : ∀ j, i ≤ j → j < end_ → get s j = get t j)
    (ok : sf_prefix s i end_ compact v) : sf_prefix t i end_ compact v := by
  obtain ⟨⟨⟨il,ltEnd,bound⟩,nonneg⟩,yes,no⟩ := ok
  have boundT : end_ ≤ len t := by omega
  refine ⟨⟨⟨il,ltEnd,boundT⟩,nonneg⟩,?_,?_⟩
  · intro mode
    obtain ⟨endpoint,encoded⟩ := yes mode
    obtain ⟨n,width,word⟩ := source_word _ _ _ encoded
    have shared : Word 128 (get t) i v n :=
      word_congr word (fun j h => agree (i+j) (by omega) (by omega))
    exact ⟨endpoint, (word_source _ _ _ _ shared dt il (by omega)).1⟩
  · intro mode
    obtain ⟨endpoint,read⟩ := no mode
    have fixed := fixed_window s t i 8 ds dt il (by omega) (by omega)
      (fun j h => agree (i+j) (by omega) (by omega))
    exact ⟨endpoint, fixed.symm.trans read⟩

open Lean in
run_cmd
  for n in [`NativeProof.GeneratedRadix.source_word, `NativeProof.GeneratedRadix.word_source,
      `NativeProof.GeneratedRadix.observed_digits, `NativeProof.GeneratedRadix.write_final,
      `NativeProof.GeneratedRadix.read_final, `NativeProof.GeneratedRadix.var_unique,
      `NativeProof.GeneratedRadix.prefix_unique, `NativeProof.GeneratedRadix.decimal_digit,
      `NativeProof.GeneratedRadix.prefix_window] do
    for a in ← collectAxioms n do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "Unexpected assumption {a} in {n}"

end NativeProof.GeneratedRadix
