import DeltaInput
import DeltaChecked

/-!
Resolve the explicit slow dispatch from DeltaInput using the checked
row helper and the slow loop's projected column reads. A slow run uses
the original totals and starts at index zero. The complete typed
projection covers malformed shapes, both guarded loops and either
kind of termination. Memory decoding and machine code are outside it.
-/
namespace NiuePay.Batch.DeltaTotal
open DeltaColumns DeltaPublish
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192

def slowLoop (n : Lengths) (t : Totals) (i : Word) : List Row → Option (Outcome Totals)
  | [] => if i = n.kind then some ⟨t, n.kind, 0⟩ else none
  | r :: tail =>
    if i < n.kind then
      match slowArguments n i r with
      | none => none
      | some row =>
        match DeltaChecked.rowCore t row with
        | none => none
        | some (next, rc) =>
          if rc = 0 then
            if i.toNat + 1 < 2^64 then slowLoop n next (i + 1) tail else none
          else some ⟨next, i, rc⟩
    else none

def run (n : Lengths) (s : Totals) (rows : List Row) : Option (Outcome Totals) :=
  match DeltaInput.run n s rows with
  | none => none
  | some (.returned out) => some out
  | some .fallback => slowLoop n s 0 rows

variable {n : Lengths} {s t u : Totals} {rows : List Row} {out : Outcome Totals}

private theorem oneRow {i : Word} {r : Row} {rc : Nat}
    (valid : n.valid) (inside : i < n.kind) (one : step t r = (u, rc)) (tail : List Row) :
    slowLoop n t i (r :: tail) =
      if rc = 0 then slowLoop n u (i + 1) tail else some ⟨u, i, rc⟩ := by
  have add : i.toNat + 1 < 2^64 := by
    have lt := BitVec.lt_def.mp inside
    have small := valid.1
    omega
  simp only [slowLoop, if_pos inside, slowReads valid inside, DeltaChecked.rowEq, one, if_pos add]

/-- A committed prefix advances the checked accumulator once per row,
without inspecting any part of the suffix. No headroom is required. -/
theorem heads (valid : n.valid) (commits : Accepted step s rows u)
    (len : rows.length ≤ n.kind.toNat) :
    ∃ i : Word, i.toNat = rows.length ∧
      ∀ tail, slowLoop n s 0 (rows ++ tail) = slowLoop n u i tail := by
  induction commits with
  | nil => exact ⟨0, rfl, fun _ => rfl⟩
  | @snoc t next done row prior one ih =>
    simp only [List.length_append, List.length_singleton] at len ⊢
    obtain ⟨i, used, path⟩ := ih (by omega)
    have lt : i.toNat < n.kind.toNat := by omega
    refine ⟨i + 1, (increment valid lt).trans (by rw [used]), ?_⟩
    intro tail
    rw [List.append_assoc, path, List.singleton_append,
        oneRow valid (BitVec.lt_def.mpr lt) one, if_pos rfl]

theorem completed (valid : n.valid) (commits : Accepted step s rows u)
    (size : rows.length = n.kind.toNat) :
    slowLoop n s 0 rows = some ⟨u, n.kind, 0⟩ := by
  obtain ⟨i, used, path⟩ := heads valid commits (Nat.le_of_eq size)
  have last : i = n.kind := BitVec.eq_of_toNat_eq (used.trans size)
  have finish := path []
  rw [List.append_nil, last, slowLoop, if_pos rfl] at finish
  exact finish

/-- A checked overflow refusal has the same prefix semantics as any
other error. Neither the failing row nor its suffix enters the totals. -/
theorem stopped {row : Row} {rc : Nat} (valid : n.valid)
    (commits : Accepted step s rows u) (inside : rows.length < n.kind.toNat)
    (fail : step u row = (u, rc)) (bad : rc ≠ 0) (tail : List Row) :
    slowLoop n s 0 (rows ++ row :: tail) = some ⟨u, BitVec.ofNat 64 rows.length, rc⟩ := by
  obtain ⟨i, used, path⟩ := heads valid commits (Nat.le_of_lt inside)
  have lt : i < n.kind := BitVec.lt_def.mpr (by omega)
  have index : BitVec.ofNat 64 rows.length = i := by
    rw [← used, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [path, oneRow valid lt fail, if_neg bad, index]

/-- Replay the checked result under either decision of the fast guard. -/
theorem exactRun (valid : n.valid) (size : rows.length = n.kind.toNat)
    (checked : Exact step s rows out) : run n s rows = some out := by
  by_cases ok : guardCore s n.kind
  · rw [run, DeltaInput.selected valid ok, (DeltaBatch.exact_iff valid size ok).mpr checked]
    rfl
  rw [run, (DeltaInput.fallback n s rows).mpr ⟨valid, ok⟩]
  change slowLoop n s 0 rows = some out
  obtain ⟨done, tail, rfl, used, commits, stop⟩ := checked
  cases tail with
  | nil =>
    change out.code = 0 at stop
    rw [List.append_nil] at size ⊢
    have last : n.kind = out.accepted := BitVec.eq_of_toNat_eq (size.symm.trans used)
    rw [completed valid commits size, last, ← stop]
  | cons row rest =>
    change out.code ≠ 0 ∧ out.code ≤ 6 ∧ step out.totals row = (out.totals, out.code) at stop
    rw [List.length_append, List.length_cons] at size
    rw [stopped valid commits (by omega) stop.2.2 stop.1, used,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Every shape and opening total returns a checked outcome. For a
malformed shape no assumption about the supplied data is needed. -/
theorem batch (n : Lengths) (s : Totals) (rows : List Row)
    (size : n.valid → rows.length = n.kind.toNat) :
    ∃ out, run n s rows = some out ∧ BatchPost n s rows out ∧
      (roomLoop step n s rows).returns .entry out := by
  obtain ⟨out, post, ref, _⟩ := DeltaLedger.batch n s rows size
  refine ⟨out, ?_, post, ref⟩
  rcases post.shape with ⟨bad, rfl⟩ | ⟨valid, checked⟩
  · rw [run, DeltaInput.invalid bad]
  · exact exactRun valid (size valid) checked

#print axioms heads
#print axioms completed
#print axioms stopped
#print axioms exactRun
#print axioms batch
end NiuePay.Batch.DeltaTotal
