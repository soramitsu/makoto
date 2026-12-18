import LocalWire

/-!
Read a binary snapshot independently of the Python numeral writer.
Folding from the end starts a new packed word at each LF. Preserve
unterminated lines and zero bytes too, so the transport cannot silently
repair a malformed input before the log reader sees it.
-/
namespace NativeProof.LocalTransport
open LocalWireBytes (unpack)

private def step (b : Nat) (ns : List Nat) : List Nat :=
  if b = 10 then 266 :: ns else
    match ns with
    | [] => [b + 256]
    | n :: rest => (b + 256*n) :: rest

def codes (bs : List Nat) := bs.foldr step []

private theorem positive (bs : List Nat) : ∀ n ∈ codes bs, 0 < n := by
  induction bs with
  | nil => simp [codes]
  | cons b bs ih =>
    change ∀ n ∈ step b (codes bs), 0 < n
    unfold step
    split
    · simpa using ih
    · cases h : codes bs with
      | nil => simp
      | cons n ns =>
        rw [h] at ih
        have pos := ih n List.mem_cons_self
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨by omega, fun k mem => ih k (List.mem_cons_of_mem _ mem)⟩

private theorem byte {b n : Nat} (small : b < 256) (pos : 0 < n) :
    unpack (b + 256*n) = b :: unpack n := by
  rw [unpack, if_neg (by omega), show (b + 256*n) % 256 = b by omega,
    show (b + 256*n) / 256 = n by omega]

theorem recover {bs : List Nat} (ok : ∀ b ∈ bs, b < 256) :
    LocalWire.bytes (codes bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have tail := ih fun k mem => ok k (List.mem_cons_of_mem _ mem)
    have small := ok b List.mem_cons_self
    have endWord : unpack 1 = [] := by rw [unpack, if_pos (by decide)]
    change LocalWire.bytes (step b (codes bs)) = b :: bs
    unfold step
    split
    · subst b
      change unpack (10 + 256*1) ++ LocalWire.bytes (codes bs) = _
      rw [byte small (by decide), endWord, tail]
      rfl
    · cases h : codes bs with
      | nil =>
        rw [h] at tail
        rw [← tail]
        change (unpack (b + 256*1) ++ []) = [b]
        rw [byte small (by decide), endWord]
        rfl
      | cons n ns =>
        have pos := positive bs n (by rw [h]; exact List.mem_cons_self)
        rw [h] at tail
        simp only [LocalWire.bytes, List.map_cons, List.flatten_cons, byte small pos,
          List.cons_append] at tail ⊢
        rw [tail]

theorem injective {xs ys : List Nat} (x : ∀ b ∈ xs, b < 256) (y : ∀ b ∈ ys, b < 256) :
    codes xs = codes ys ↔ xs = ys := by
  constructor
  · intro h
    exact (recover x).symm.trans ((congrArg LocalWire.bytes h).trans (recover y))
  · rintro rfl
    rfl

-- The file read and elaborator provide input only. All five equalities
-- to the separately constructed numerals are checked in the kernel.
open Lean Elab Term in
elab "observerBytes% " path:str : term => do
  let raw ← IO.FS.readBinFile path.getString
  let ns := codes (raw.data.toList.map UInt8.toNat)
  Meta.mkListLit (mkConst ``Nat) (ns.map mkRawNatLit)

theorem controls :
    codes [] = [] ∧ codes [10,10] = [266,266] ∧
    codes [0,10,0] = [68096,256] ∧
    codes [255,0] ≠ codes [255] ∧ codes [13,10] ≠ codes [10] := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``recover
  checkNativeProofAxioms ``injective
  checkNativeProofAxioms ``controls

end NativeProof.LocalTransport
