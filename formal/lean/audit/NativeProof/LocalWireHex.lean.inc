import LocalWireBytes

/-!
Every successful read of a byte image determines its original spelling.
The dash denotes the empty image. Every pair of lowercase
hexadecimal digits fits a byte before conversion to UInt8.
-/
namespace NativeProof.LocalWireBytes

private theorem value_digit {a x : Nat} (ok : value a = some x) :
    x < 16 ∧ digit x = a := by
  unfold value at ok
  split at ok
  · cases ok
    rw [digit, if_pos (by omega)]
    omega
  · split at ok
    · cases ok
      rw [digit, if_neg (by omega)]
      omega
    · contradiction

private theorem spelling {xs : List Nat} {bs : TableABI.Raw}
    (ok : fromPairs xs = some bs) : xs = bs.flatMap pair := by
  induction xs using fromPairs.induct generalizing bs with
  | case1 =>
    simp [fromPairs] at ok
    subst bs
    rfl
  | case3 => contradiction
  | case2 a b tail ih =>
    simp only [fromPairs, bind, Option.bind_eq_some_iff, Option.some.injEq, pure] at ok
    obtain ⟨x, ha, y, hb, rest, hr, rfl⟩ := ok
    obtain ⟨hx, da⟩ := value_digit ha
    obtain ⟨hy, db⟩ := value_digit hb
    have fits : (UInt8.ofNat (16*x+y)).toNat = 16*x+y :=
      UInt8.toNat_ofNat_of_lt (by change 16*x+y < 256; omega)
    rw [List.flatMap_cons, pair, fits,
      show (16*x+y)/16 = x by omega, show (16*x+y)%16 = y by omega, da, db, ih hr]
    rfl

theorem hex_iff {xs : List Nat} {bs : TableABI.Raw} : unhex xs = some bs ↔ xs = hex bs := by
  refine ⟨fun ok => ?_, fun eq => eq ▸ images bs⟩
  unfold unhex at ok
  split at ok
  · cases ok
    assumption
  · split at ok
    · contradiction
    · have eq := spelling ok
      cases bs with
      | nil =>
        subst xs
        contradiction
      | cons => exact eq

run_cmd do
  checkNativeProofAxioms ``hex_iff

end NativeProof.LocalWireBytes
