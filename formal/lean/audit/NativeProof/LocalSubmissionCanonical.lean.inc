import LocalSubmission
import LocalSubmissionWord

/-!
Recheck the length, sentinel and LF flag of every operation by kernel
reduction. In particular, the line assembler resets its scale after
an LF, so equality of completed lines alone cannot validate this size.
-/
namespace NativeProof.LocalSubmissionCanonical
open LocalSubmissionRead (route width ending payload)
open LocalSubmissionWord (word fields Fields)
open LocalWireBytes (pack unpack)

def lastByte (n k : Nat) : Option Nat :=
  if k = 0 then none else some (n / 256^(k-1) % 256)

def good (n : Nat) : Bool :=
  decide (width n ≤ 4096) &&
  (payload n / 256^width n == 1) &&
  (ending n == if lastByte (payload n) (width n) = some 10 then 1 else 0) &&
  (route n % 4 == 2 || width n == 0)

private theorem digits {k n : Nat} (h : n / 256^k = 1) :
    (unpack n).length = k ∧ pack (unpack n) = n ∧
    (unpack n).getLast? = lastByte n k ∧ (∀ b ∈ unpack n, b < 256) := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.pow_zero, Nat.div_one] at h
    subst n
    rw [unpack, if_pos (by decide)]
    simp [pack, lastByte]
  | succ k ih =>
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at h
    have large : 256 ≤ n := by
      apply Nat.le_of_not_gt
      intro lt
      rw [Nat.div_eq_of_lt lt, Nat.zero_div] at h
      contradiction
    obtain ⟨len, bytes, last, bound⟩ := ih h
    rw [unpack, if_neg (by omega)]
    refine ⟨by simp [len], ?_, ?_, ?_⟩
    · rw [pack, bytes]
      omega
    · cases k with
      | zero =>
        have nil := List.length_eq_zero_iff.mp len
        simp [nil, lastByte]
      | succ k =>
        rw [List.getLast?_cons_of_ne_nil (by intro empty; simp [empty] at len), last]
        simp [lastByte, Nat.pow_succ', Nat.div_div_eq_div_mul]
    · intro b hb
      rcases List.mem_cons.mp hb with eq | hit
      · rw [eq]; omega
      · exact bound b hit

theorem canonical {n : Nat} (ok : good n = true) :
    (fields n).Valid ∧ word (fields n) = n ∧
    (route n % 4 ≠ 2 → (fields n).data = []) := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true] at ok
  obtain ⟨⟨⟨limit, sent⟩, lf⟩, op⟩ := ok
  obtain ⟨len, bytes, last, bound⟩ := digits sent
  refine ⟨?_, ?_, ?_⟩
  · unfold fields
    refine ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), ?_, len.symm, limit, ?_, bound⟩
    · simp only [route]; omega
    · simp only [last, lf, beq_iff_eq]
  · unfold word fields
    simp only [bytes]
    unfold route width ending payload
    omega
  · intro other
    exact List.length_eq_zero_iff.mp (len.trans (op.resolve_left other))

theorem atCall {calls hooks js : List Nat} {f : LocalProcess.Files} {r : LocalProcess.Run}
    (seen : LocalSubmission.Verified calls hooks js f r)
    (ok : calls.all good = true) {n : Nat} (hit : n ∈ hooks) :
    (fields n).Valid ∧ word (fields n) = n ∧
    ∀ other : Fields, other.Valid → word other = n → other = fields n := by
  rw [seen.agreement] at hit
  obtain ⟨valid, exactWord, _⟩ := canonical (List.all_eq_true.mp ok n hit)
  exact ⟨valid, exactWord, fun other v eq =>
    LocalSubmissionWord.injective v valid (eq.trans exactWord.symm)⟩

theorem controls :
    let lf := 2 + 4*65 + 262144*(1 + 8192*(1 + 2*266))
    good lf = true ∧ good (lf + 262144) = false ∧
    good (lf - 2147483648) = false ∧ good (lf + 1) = false ∧
    good (lf + 4294967296*256) = false := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``canonical
  checkNativeProofAxioms ``atCall
  checkNativeProofAxioms ``controls

end NativeProof.LocalSubmissionCanonical
