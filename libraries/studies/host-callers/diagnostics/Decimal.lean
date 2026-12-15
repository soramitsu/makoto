import Lean

/-! Arithmetic and output model of itoa::format_magnitude.

The two u64 limbs carry a number in base 2^64. The nonzero-high path
divides by 10 in base 2^32 and rejoins its two low quotient words.
Each recursive call reserves a byte by reducing the exclusive limit.
A successful return writes the next digit in place. The sign is written
last. This proof assumes the list model of Makoto reads and updates.
It does not derive that correspondence from compiler output.
-/
namespace Itoa

def wide (hi lo : Nat) := hi * 18446744073709551616 + lo

def divide (hi lo : Nat) : Nat × Nat × Nat :=
  if hi = 0 then (0, lo / 10, 48 + lo % 10) else
  let middle := (hi % 10) * 4294967296 + lo / 4294967296
  let last := (middle % 10) * 4294967296 + lo % 4294967296
  (hi / 10, (middle / 10) * 4294967296 + last / 10, 48 + last % 10)

private theorem partial_bound (a b : Nat) (hb : b < 4294967296) :
    (a % 10) * 4294967296 + b < 10 * 4294967296 := by omega

private theorem limb_bounds (m l lo : Nat)
    (hm : m < 10 * 4294967296) (hl : l < 10 * 4294967296) :
    m < 2^64 ∧ l < 2^64 ∧ m / 10 < 2^32 ∧ l / 10 < 2^32 ∧
    (m / 10) * 4294967296 + l / 10 < 2^64 ∧
    48 + l % 10 < 256 ∧ 48 + lo % 10 < 256 := by
  have : m / 10 < 4294967296 := by omega
  have : l / 10 < 4294967296 := by omega
  omega

theorem intermediate_bounds (hi lo : Nat) (hl : lo < 2^64) :
    let middle := (hi % 10) * 4294967296 + lo / 4294967296
    let last := (middle % 10) * 4294967296 + lo % 4294967296
    middle < 10 * 2^32 ∧ last < 10 * 2^32 ∧ middle < 2^64 ∧ last < 2^64 ∧
    middle / 10 < 2^32 ∧ last / 10 < 2^32 ∧
    (middle / 10) * 4294967296 + last / 10 < 2^64 ∧
    48 + last % 10 < 256 ∧ 48 + lo % 10 < 256 := by
  let m := (hi % 10) * 4294967296 + lo / 4294967296
  have hm := partial_bound hi (lo / 4294967296) (by omega)
  have hlast := partial_bound m (lo % 4294967296) (by omega)
  exact ⟨hm, hlast, limb_bounds _ _ lo hm hlast⟩

private theorem recompose (hi lo m l a b c d e f g h : Nat)
    (h₁ : hi = 10 * a + b) (h₂ : lo = 4294967296 * c + d)
    (h₃ : m = 4294967296 * b + c) (h₄ : m = 10 * e + f)
    (h₅ : l = 4294967296 * f + d) (h₆ : l = 10 * g + h) :
    wide hi lo = 10 * wide a (e * 4294967296 + g) + h := by
  unfold wide
  omega

private theorem quotient_digit (n q r : Nat) (h : n = 10 * q + r) (hr : r < 10) :
    q = n / 10 ∧ 48 + r = 48 + n % 10 := by omega

theorem divide_spec (hi lo : Nat) (hh : hi < 2^64) (hl : lo < 2^64) :
    (divide hi lo).1 < 2^64 ∧ (divide hi lo).2.1 < 2^64 ∧
    wide (divide hi lo).1 (divide hi lo).2.1 = wide hi lo / 10 ∧
    (divide hi lo).2.2 = 48 + wide hi lo % 10 := by
  unfold divide
  split
  · rename_i zero
    subst hi
    simp only [wide, Nat.zero_mul, Nat.zero_add, and_true]
    omega
  · let m := (hi % 10) * 4294967296 + lo / 4294967296
    let l := (m % 10) * 4294967296 + lo % 4294967296
    obtain ⟨_, _, _, _, _, _, low, _, _⟩ := intermediate_bounds hi lo hl
    have eq := recompose hi lo m l (hi / 10) (hi % 10) (lo / 4294967296)
      (lo % 4294967296) (m / 10) (m % 10) (l / 10) (l % 10)
      (Nat.div_add_mod hi 10).symm (Nat.div_add_mod lo 4294967296).symm
      (by unfold m; rw [Nat.mul_comm]) (Nat.div_add_mod m 10).symm
      (by unfold l; rw [Nat.mul_comm]) (Nat.div_add_mod l 10).symm
    exact ⟨show hi / 10 < 2^64 by omega, low, quotient_digit _ _ _ eq (Nat.mod_lt _ (by decide))⟩

def digits (n : Nat) : Nat :=
  if n < 10 then 1 else 1 + digits (n / 10)
termination_by n
decreasing_by omega

def decimal (data : List Nat) (start finish n : Nat) : Prop :=
  start < finish ∧ finish ≤ data.length ∧ data[finish - 1]? = some (48 + n % 10) ∧
    (if n < 10 then finish = start + 1 else decimal data start (finish - 1) (n / 10))
termination_by n
decreasing_by omega

theorem digits_pos (n : Nat) : 0 < digits n := by
  rw [digits]
  split <;> omega

private theorem digits_bound (n k : Nat) (pos : 0 < k) (bound : n < 10^k) :
    digits n ≤ k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [digits]
    split
    · omega
    · have hk : 0 < k := by
        cases k
        · simp at bound
          contradiction
        · omega
      rw [Nat.pow_succ] at bound
      have := ih (n / 10) hk (by omega)
      omega

private theorem preserve (data : List Nat) (start finish n i b : Nat)
    (dec : decimal data start finish n) (outside : i < start ∨ finish ≤ i) :
    decimal (data.set i b) start finish n := by
  rw [decimal] at dec ⊢
  obtain ⟨first, last, digit, prior⟩ := dec
  rw [List.length_set, List.getElem?_set_ne (by omega)]
  refine ⟨first, last, digit, ?_⟩
  by_cases h : n < 10
  · rw [if_pos h] at prior ⊢
    exact prior
  · rw [if_neg h] at prior ⊢
    exact preserve data start (finish - 1) (n / 10) i b prior (by omega)
termination_by n
decreasing_by omega

def unsigned (out : List Nat) (start : Nat) : Nat → Nat → Nat → Option Nat × List Nat
  | 0, _, _ => (none, out)
  | limit + 1, hi, lo =>
    if start ≥ limit + 1 then (none, out) else
    let qr := divide hi lo
    if hi = 0 ∧ lo < 10 then (some (start + 1), out.set start qr.2.2) else
    match unsigned out start limit qr.1 qr.2.1 with
    | (none, data) => (none, data)
    | (some stop, data) => (some (stop + 1), data.set stop qr.2.2)

def unsignedContract (out : List Nat) (start limit n : Nat) (r : Option Nat × List Nat) : Prop :=
  match r.1 with
  | none => r.2 = out ∧ limit < start + digits n
  | some stop =>
    start < stop ∧ stop ≤ limit ∧ stop = start + digits n ∧ r.2.length = out.length ∧
    decimal r.2 start stop n ∧ ∀ i, i < start ∨ stop ≤ i → r.2[i]? = out[i]?

theorem unsigned_spec (out : List Nat) (start limit hi lo : Nat)
    (fits : limit ≤ out.length) (hh : hi < 2^64) (hl : lo < 2^64) :
    unsignedContract out start limit (wide hi lo) (unsigned out start limit hi lo) := by
  induction limit generalizing hi lo with
  | zero =>
    have := digits_pos (wide hi lo)
    exact ⟨rfl, by omega⟩
  | succ limit ih =>
    rw [unsigned]
    split
    · have := digits_pos (wide hi lo)
      exact ⟨rfl, by omega⟩
    obtain ⟨h₁, h₂, hq, hr⟩ := divide_spec hi lo hh hl
    have small : hi = 0 ∧ lo < 10 ↔ wide hi lo < 10 := by unfold wide; omega
    simp only [small, hr]
    split
    · rename_i single
      simp only [unsignedContract, List.length_set]
      rw [digits, if_pos single]
      refine ⟨by omega, by omega, rfl, trivial, ?_, ?_⟩
      · rw [decimal, if_pos single, Nat.add_sub_cancel, List.length_set, List.getElem?_set_self (by omega)]
        exact ⟨by omega, by omega, rfl, rfl⟩
      · intro i outside
        exact List.getElem?_set_ne (by omega)
    · rename_i multi
      have sub := ih _ _ (by omega) h₁ h₂
      rw [hq] at sub
      generalize unsigned out start limit (divide hi lo).1 (divide hi lo).2.1 = prior at sub ⊢
      rcases prior with ⟨_ | stop, data⟩
      · simp only [unsignedContract] at sub ⊢
        rw [digits, if_neg multi]
        exact ⟨sub.1, by omega⟩
      · simp only [unsignedContract] at sub ⊢
        obtain ⟨first, last, width, length, dec, frame⟩ := sub
        rw [digits, if_neg multi, List.length_set]
        refine ⟨by omega, by omega, by omega, length, ?_, ?_⟩
        · rw [decimal, if_neg multi, Nat.add_sub_cancel, List.length_set, List.getElem?_set_self (by omega)]
          exact ⟨by omega, by omega, rfl, preserve data start stop _ _ _ dec (by omega)⟩
        · intro i outside
          rw [List.getElem?_set_ne (by omega)]
          exact frame i (by omega)

def printMagnitude (out : List Nat) (start : Nat) (neg : Bool) (hi lo : Nat) :
    Option Nat × List Nat :=
  if neg then
    if start ≥ out.length then (none, out) else
    match unsigned out (start + 1) out.length hi lo with
    | (none, data) => (none, data)
    | (some stop, data) => (some stop, data.set start 45)
  else unsigned out start out.length hi lo

def formatted (orig data : List Nat) (start finish : Nat) (n : Int) : Prop :=
  start < finish ∧ finish ≤ data.length ∧ orig.length = data.length ∧
  (if n < 0 then data[start]? = some 45 ∧ decimal data (start + 1) finish n.natAbs
   else decimal data start finish n.natAbs) ∧
  ∀ i, i < start ∨ finish ≤ i → data[i]? = orig[i]?

def contract (orig : List Nat) (start : Nat) (n : Int) (r : Option Nat × List Nat) : Prop :=
  match r.1 with
  | some finish => formatted orig r.2 start finish n ∧ finish ≤ start + 40
  | none => r.2 = orig ∧ orig.length < start + (if n < 0 then 1 + digits n.natAbs else digits n.natAbs)

theorem magnitude_spec (orig : List Nat) (start : Nat) (neg : Bool) (hi lo : Nat)
    (hh : hi < 2^64) (hl : lo < 2^64) (nz : neg → hi > 0 ∨ lo > 0) :
    contract orig start (if neg then -(wide hi lo : Int) else wide hi lo)
      (printMagnitude orig start neg hi lo) := by
  have bound := digits_bound (wide hi lo) 39 (by decide) (by unfold wide; omega)
  cases neg
  · have main := unsigned_spec orig start orig.length hi lo (by omega) hh hl
    simp only [printMagnitude, Bool.false_eq_true, if_false]
    generalize unsigned orig start orig.length hi lo = r at main ⊢
    rcases r with ⟨_ | stop, data⟩
    · simpa only [unsignedContract, contract, Int.natAbs_natCast,
        show ¬ (wide hi lo : Int) < 0 by omega, if_false] using main
    · simp only [unsignedContract] at main
      obtain ⟨first, last, width, length, dec, frame⟩ := main
      simp only [contract, formatted, Int.natAbs_natCast,
        show ¬ (wide hi lo : Int) < 0 by omega, if_false]
      exact ⟨⟨first, by omega, length.symm, dec, frame⟩, by omega⟩
  · have sign : -(wide hi lo : Int) < 0 := by
      specialize nz rfl
      unfold wide
      omega
    simp only [printMagnitude, if_true]
    split
    · simp only [contract, sign, if_true, Int.natAbs_neg, Int.natAbs_natCast]
      exact ⟨trivial, by omega⟩
    · have main := unsigned_spec orig (start + 1) orig.length hi lo (by omega) hh hl
      generalize unsigned orig (start + 1) orig.length hi lo = r at main ⊢
      rcases r with ⟨_ | stop, data⟩
      · simp only [unsignedContract] at main
        simp only [contract, sign, if_true, Int.natAbs_neg, Int.natAbs_natCast]
        exact ⟨main.1, by omega⟩
      · simp only [unsignedContract] at main
        obtain ⟨first, last, width, length, dec, frame⟩ := main
        simp only [contract, formatted, sign, if_true, Int.natAbs_neg, Int.natAbs_natCast,
          List.length_set]
        refine ⟨⟨by omega, by omega, length.symm, ⟨List.getElem?_set_self (by omega),
          preserve data _ _ _ _ _ dec (by omega)⟩, ?_⟩, by omega⟩
        intro i outside
        rw [List.getElem?_set_ne (by omega)]
        exact frame i (by omega)

def printI64 (orig : List Nat) (start : Nat) (x : Int) :=
  if x ≥ 0 then printMagnitude orig start false 0 x.toNat
  else printMagnitude orig start true 0 ((-(x+1)).toNat + 1)

def printI128 (orig : List Nat) (start : Nat) (hi : Int) (lo : Nat) :=
  if hi ≥ 0 then printMagnitude orig start false hi.toNat lo
  else
    let low := if lo = 0 then 0 else 18446744073709551615 - lo + 1
    let carry := if lo = 0 then 1 else 0
    let high := (-(hi + 1)).toNat + carry
    printMagnitude orig start true high low

attribute [local irreducible] contract printMagnitude unsigned

theorem u64_spec (orig : List Nat) (start x : Nat) (h : x < 2^64) :
    contract orig start x (printMagnitude orig start false 0 x) := by
  simpa only [wide, Nat.zero_mul, Nat.zero_add, if_neg (by decide : ¬ (false = true))] using
    magnitude_spec orig start false 0 x (by decide) h (by simp)

theorem u128_spec (orig : List Nat) (start hi lo : Nat) (hh : hi < 2^64) (hl : lo < 2^64) :
    contract orig start (wide hi lo) (printMagnitude orig start false hi lo) := by
  simpa using magnitude_spec orig start false hi lo hh hl (by simp)

theorem i64_spec (orig : List Nat) (start : Nat) (x : Int)
    (h : -(2^63) ≤ x ∧ x < 2^63) :
    contract orig start x (printI64 orig start x) := by
  unfold printI64
  by_cases hx : x ≥ 0
  · rw [if_pos hx]
    have p := u64_spec orig start x.toNat (by omega)
    rw [Int.toNat_of_nonneg hx] at p
    exact p
  · rw [if_neg hx]
    let m := (-(x+1)).toNat + 1
    have p := magnitude_spec orig start true 0 m (by decide)
      (by unfold m; omega) (by unfold m; omega)
    have hwide : wide 0 m = m := by rw [wide, Nat.zero_mul, Nat.zero_add]
    rw [if_pos rfl, hwide, show -(m : Int) = x by unfold m; omega] at p
    exact p

theorem i128_spec (orig : List Nat) (start : Nat) (hi : Int) (lo : Nat)
    (hh : -(2^63) ≤ hi ∧ hi < 2^63) (hl : lo < 2^64) :
    contract orig start (hi * 18446744073709551616 + lo) (printI128 orig start hi lo) := by
  unfold printI128
  by_cases hx : hi ≥ 0
  · rw [if_pos hx]
    have p := u128_spec orig start hi.toNat lo (by omega) hl
    have e : (wide hi.toNat lo : Int) = hi * 18446744073709551616 + lo := by unfold wide; omega
    rw [e] at p
    exact p
  · rw [if_neg hx]
    let low := if lo = 0 then 0 else 18446744073709551615 - lo + 1
    let high := (-(hi + 1)).toNat + (if lo = 0 then 1 else 0)
    have e : -(wide high low : Int) = hi * 18446744073709551616 + lo := by
      unfold wide high low
      split <;> omega
    have p := magnitude_spec orig start true high low
      (by unfold high; split <;> omega)
      (by unfold low; split <;> omega)
      (by unfold high low; split <;> omega)
    rw [if_pos rfl, e] at p
    exact p

end Itoa

open Lean in
run_cmd do
  for name in [`Itoa.intermediate_bounds, `Itoa.unsigned_spec, `Itoa.u64_spec,
               `Itoa.u128_spec, `Itoa.i64_spec, `Itoa.i128_spec] do
    for axiomName in ← collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError "Unexpected assumption {axiomName} in {name}"
