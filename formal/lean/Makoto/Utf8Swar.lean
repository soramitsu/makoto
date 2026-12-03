import Makoto.Utf8

/-! Byte arithmetic in the eight-lane Makoto implementation recognized by
    the compiler. The packed biased additions have no cross-lane carry. The
    high bits used for lead, continuation and second-byte tests are checked
    against the scalar UTF-8 ranges. -/
namespace Makoto.Utf8.Swar

/-- A little-endian word, before truncation to its number of bytes. -/
def pack : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * pack bs

def digit (word : Nat) : Nat → Nat
  | 0 => word % 256
  | i+1 => digit (word / 256) i

private theorem digit_pack (bytes : List Nat) (i : Nat) (bounded : ∀ x ∈ bytes, x < 256) :
    digit (pack bytes) i = bytes[i]?.getD 0 := by
  induction bytes generalizing i with
  | nil =>
    simp only [pack, List.getElem?_nil, Option.getD_none]
    induction i with
    | zero => rfl
    | succ n ih => exact ih
  | cons b bs ih =>
    have hb := bounded b List.mem_cons_self
    have ht : ∀ x ∈ bs, x < 256 := fun x hx => bounded x (List.mem_cons_of_mem b hx)
    cases i with
    | zero => simp [pack, digit, Nat.mod_eq_of_lt hb]
    | succ j =>
      have quotient : (b + 256 * pack bs) / 256 = pack bs := by omega
      simpa only [pack, digit, quotient, List.getElem?_cons_succ] using ih j ht

private theorem bias_sum (xs : List Nat) (c : Nat) :
    pack (xs.map (fun b => b % 128)) + pack (List.replicate xs.length c) =
      pack (xs.map (fun b => b % 128 + c)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ, pack]
    omega

/-- Masking off every top bit before adding a repeated bias ≤127 leaves each
    output byte equal to that lane's own biased value. -/
theorem bias_lane (bytes : List Nat) (c i : Nat) (hc : c ≤ 127) :
    digit (pack (bytes.map (fun b => b % 128)) + pack (List.replicate bytes.length c)) i =
    (bytes.map (fun b => b % 128 + c))[i]?.getD 0 := by
  rw [bias_sum]
  apply digit_pack
  intro x hx
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
  omega

private abbrev B := BitVec 8
private def byte (x : Fin 256) : B := BitVec.ofNat 8 x.val
private def biased (x c : B) := x &&& ((x &&& 0x7f) + c)
private def equalMask (x k : B) :=
  let diff := x ^^^ k
  ~~~(((diff &&& 0x7f) + 0x7f) ||| diff)
private def illegal (x : B) : B :=
  x &&& (((x <<< 1) &&& ~~~((x &&& 0x7f) + 0x3e)) ||| ((x &&& 0x7f) + 0x0b))
private def second (p b : B) : B :=
  let a0 := b <<< 2
  let a90 := a0 ||| (b <<< 3)
  let starts := equalMask (p &&& 0xef) 0xe0
  (starts &&& ~~~(a0 ||| ((p &&& b) <<< 3))) |||
    (equalMask p 0xed &&& a0) ||| (biased p 0x0c &&& a90)

set_option maxRecDepth 8192 in
/-- Each high bit produced by the Makoto SWAR classifier agrees with the
    threshold used in the native lane check. -/
theorem byte_flags : ∀ x : Fin 256,
    let w := byte x
    ((w &&& (w <<< 1)).msb = true ↔ 0xc0 ≤ x.val) ∧
    ((biased w 0x20).msb = true ↔ 0xe0 ≤ x.val) ∧
    ((biased w 0x10).msb = true ↔ 0xf0 ≤ x.val) ∧
    ((w &&& ~~~(w <<< 1)).msb = true ↔ 0x80 ≤ x.val ∧ x.val < 0xc0) ∧
    ((illegal w).msb = true ↔ x.val = 0xc0 ∨ x.val = 0xc1 ∨ 0xf4 < x.val) ∧
    ((equalMask (w &&& 0xef) 0xe0).msb = true ↔ x.val = 0xe0 ∨ x.val = 0xf0) ∧
    ((equalMask w 0xed).msb = true ↔ x.val = 0xed) ∧
    ((biased w 0x0c).msb = true ↔ 0xf4 ≤ x.val) := by decide

set_option maxRecDepth 8192 in
private theorem special_second : ∀ b : Fin 256, 0x80 ≤ b.val → b.val < 0xc0 →
    ((second 0xe0 (byte b)).msb = false ↔ 0xa0 ≤ b.val) ∧
    ((second 0xed (byte b)).msb = false ↔ b.val < 0xa0) ∧
    ((second 0xf0 (byte b)).msb = false ↔ 0x90 ≤ b.val) ∧
    ((second 0xf4 (byte b)).msb = false ↔ b.val < 0x90) := by decide

/-- The second-byte SWAR expression agrees with all four restricted ranges.
    A preceding F5..FF already fails its own lead check. A non-continuation
    in a required position already fails the lead/continuation comparison. -/
theorem second_equivalent (p b : Fin 256) (hp : p.val ≤ 0xf4)
    (lo : 0x80 ≤ b.val) (hi : b.val < 0xc0) :
    (second (byte p) (byte b)).msb = false ↔ restricted p.val b.val := by
  obtain ⟨e0, ed, f0, f4⟩ := special_second b lo hi
  by_cases a : p.val = 0xe0
  · change (second (BitVec.ofNat 8 p.val) (byte b)).msb = false ↔ restricted p.val b.val
    rw [a]
    simpa [byte, restricted] using e0
  by_cases d : p.val = 0xed
  · change (second (BitVec.ofNat 8 p.val) (byte b)).msb = false ↔ restricted p.val b.val
    rw [d]
    simpa [byte, restricted] using ed
  by_cases f : p.val = 0xf0
  · change (second (BitVec.ofNat 8 p.val) (byte b)).msb = false ↔ restricted p.val b.val
    rw [f]
    simpa [byte, restricted] using f0
  by_cases v : p.val = 0xf4
  · change (second (BitVec.ofNat 8 p.val) (byte b)).msb = false ↔ restricted p.val b.val
    rw [v]
    simpa [byte, restricted] using f4
  obtain ⟨_, _, _, _, _, mix, matchEd, large⟩ := byte_flags p
  have hm : (equalMask (byte p &&& 0xef) 0xe0).msb = false := by
    cases eq : (equalMask (byte p &&& 0xef) 0xe0).msb <;> simp_all
  have hd : (equalMask (byte p) 0xed).msb = false := by
    cases eq : (equalMask (byte p) 0xed).msb <;> simp_all
  have hf : (biased (byte p) 0x0c).msb = false := by
    cases eq : (biased (byte p) 0x0c).msb <;> simp_all <;> omega
  simp only [second, BitVec.msb_or, BitVec.msb_and, hm, hd, hf, Bool.false_and, Bool.or_self]
  simp [restricted, a, d, f, v]

end Makoto.Utf8.Swar
