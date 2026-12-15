import DeltaColumns
import DeltaBatch

/-!
Run the projected shape gate and bounds-checked argument reads together
with the selected delta path. Each row supplies the typed column values
at one index. Converting memory bytes into those values and executing
the slow fallback are outside this model.
-/
namespace NiuePay.Batch.DeltaInput
open DeltaPublish DeltaColumns
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192

/-- A projection fault is represented by none. A slow dispatch is
distinct from both a returned outcome and a fault. -/
inductive Result where
  | returned (out : Outcome Totals)
  | fallback

/-- Only a successful argument read can reach the row helper. The
returned accumulator is used on refusal as well as on continuation. -/
def loop (n : Lengths) (s d : Totals) (i : Word) : List Row → Option (Outcome Totals)
  | [] => if i = n.kind then finished s d i n.kind else none
  | r :: tail =>
    if i < n.kind then
      match arguments n i r with
      | none => none
      | some (row, remaining) =>
        match DeltaRow.rowCore d row remaining with
        | none => none
        | some (next, rc) =>
          if rc = 0 then
            if i.toNat + 1 < 2^64 then loop n s next (i + 1) tail else none
          else refused s next i rc
    else none

private instance (s n) : Decidable (guardCore s n) := by
  unfold guardCore
  infer_instance

def run (n : Lengths) (s : Totals) (rows : List Row) : Option Result :=
  match shapeCore n s with
  | some out => some (.returned out)
  | none =>
    if guardCore s n.kind then
      (loop n s (initialCore s) 0 rows).map Result.returned
    else some .fallback

variable {n : Lengths} {s : Totals} {rows : List Row}

/-- The shape ensures all eight bounds checks succeed at a reached
index. The next index can be formed without a wrapping addition. -/
theorem loopEq (valid : n.valid) (s d : Totals) (i : Word) (rows : List Row) :
    loop n s d i rows = DeltaBatch.loop s d i n.kind rows := by
  induction rows generalizing d i with
  | nil => rfl
  | cons r tail ih =>
    rw [loop, DeltaBatch.loop]
    by_cases inside : i < n.kind
    · have add : i.toNat + 1 < 2^64 := by
        have lt := BitVec.lt_def.mp inside
        have small := valid.1
        omega
      simp only [if_pos inside, reads valid inside, if_pos add, ih]
      cases DeltaRow.rowCore d r (n.kind - i) with
      | none => rfl
      | some pair => cases pair; rfl
    · rw [if_neg inside, if_neg inside]

/-- Malformed shapes return before testing the balance guard or
accessing any column, independently of the supplied rows. -/
theorem invalid (bad : ¬n.valid) :
    run n s rows = some (.returned ⟨s, 0, 7⟩) := by
  rw [run, invalidShape bad]

theorem selected (valid : n.valid) (ok : guardCore s n.kind) :
    run n s rows = (DeltaBatch.run s n.kind rows).map Result.returned := by
  simp only [run, validShape valid, if_pos ok, loopEq valid, DeltaBatch.run]

/-- The slow path is explicitly left open. Reaching it requires a
well-shaped input and failure of the projected entry guard. -/
theorem fallback (n : Lengths) (s : Totals) (rows : List Row) :
    run n s rows = some .fallback ↔ n.valid ∧ ¬guardCore s n.kind := by
  by_cases valid : n.valid
  · by_cases ok : guardCore s n.kind
    · rw [selected valid ok]
      cases DeltaBatch.run s n.kind rows <;> simp [ok]
    · simp [run, validShape valid, valid, ok]
  · rw [invalid valid]
    simp [valid]

/-- For malformed inputs there is no requirement on the data. On
well-shaped inputs this theorem covers exactly the selected fast path.
The result includes the first error, accepted length and all seven sums. -/
theorem batch (n : Lengths) (s : Totals) (rows : List Row)
    (size : n.valid → rows.length = n.kind.toNat)
    (covered : n.valid → guardCore s n.kind) :
    ∃ out, run n s rows = some (.returned out) ∧ BatchPost n s rows out ∧
      (roomLoop step n s rows).returns .entry out := by
  obtain ⟨out, post, ref, _⟩ := DeltaLedger.batch n s rows size
  refine ⟨out, ?_, post, ref⟩
  rcases post.shape with ⟨bad, rfl⟩ | ⟨valid, checked⟩
  · exact invalid bad
  · have ok := covered valid
    rw [selected valid ok, (DeltaBatch.exact_iff valid (size valid) ok).mpr checked]
    rfl

/-- The dispatch itself cannot fault. The fallback tag makes no claim
about execution of the slow loop beyond the dispatch. -/
theorem noFault (n : Lengths) (s : Totals) (rows : List Row)
    (size : n.valid → rows.length = n.kind.toNat) :
    run n s rows ≠ none := by
  by_cases slow : n.valid ∧ ¬guardCore s n.kind
  · rw [(fallback n s rows).mpr slow]
    simp
  · have covered : n.valid → guardCore s n.kind := by
      intro valid
      exact Classical.byContradiction (fun h => slow ⟨valid, h⟩)
    obtain ⟨_, done, _⟩ := batch n s rows size covered
    rw [done]
    simp

#print axioms loopEq
#print axioms invalid
#print axioms selected
#print axioms fallback
#print axioms batch
#print axioms noFault
end NiuePay.Batch.DeltaInput
