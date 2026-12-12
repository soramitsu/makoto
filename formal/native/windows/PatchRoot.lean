import StackPatch
namespace Windows

private theorem put_test (n lo width v i : Nat) :
    (putBits n lo width v).testBit i = if lo ≤ i ∧ i - lo < width then v.testBit (i-lo) else n.testBit i := by
  simp only [putBits, readBits, Nat.testBit_xor, Nat.testBit_shiftLeft,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : lo ≤ i
  · by_cases h' : i - lo < width
    · have e : lo + (i - lo) = i := by omega
      simp [h, h', e]
    · simp [h, h']
  · simp [h]


private theorem put_same (n lo width v w : Nat) :
    putBits (putBits n lo width v) lo width w = putBits n lo width w := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [put_test]
  split <;> simp [*]

private theorem put_read (n lo width : Nat) :
    putBits n lo width (readBits n lo width) = n := by
  simp [putBits, readBits]

private def extract (cut x : Nat) :=
  readBits x (8*cut) 128 + 2^128 * readBits x (8*3880) 8

private theorem packed (cut x : Nat) : patchBytes cut (extract cut x) x = x := by
  have small : readBits x (8*cut) 128 < 2^128 := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hi : extract cut x >>> 128 = readBits x (8*3880) 8 := by
    rw [extract, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt small, Nat.zero_add]
  have lo : extract cut x % 2^128 = readBits x (8*cut) 128 := by
    rw [extract, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]
  unfold patchBytes
  rw [hi, put_read, ite_self]
  change putBits x (8*cut) 128 _ = _
  unfold putBits
  rw [lo, Nat.xor_self]
  simp

private theorem override (c x v : Nat) :
    patchBytes c v (patchBytes c 0 x) = patchBytes c v x := by
  unfold patchBytes
  split
  · rename_i eq
    subst c
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [put_test]
    split <;> first | rfl | split <;> simp [*]
  · exact put_same ..

theorem exists_patch {r : Option Result} {cut : Nat} {s : State}
    (h : r.map (patchResult cut 0) = some (.inr (patch cut 0 s))) :
    ∃ value, r = some (.inr (patch cut value s)) := by
  cases r with
  | none => contradiction
  | some r =>
    cases r with
    | inl => simp [patchResult] at h
    | inr t =>
      change some (Sum.inr (α := Observation) (patch cut 0 t)) = _ at h
      have ht := Sum.inr.inj (Option.some.inj h)
      let v := extract cut t.stack.bytes
      refine ⟨v, ?_⟩
      have updated := congrArg (patch cut v) ht
      have same : ∀ u, patch cut v (patch cut 0 u) = patch cut v u := by
        intro u
        simp only [patch, override]
      rw [same, same] at updated
      rw [← updated]
      simp only [patch, v, packed]

end Windows
