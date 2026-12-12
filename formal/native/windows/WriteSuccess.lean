/- Successful writes may be arbitrarily short. Retrying each suffix
   preserves the order and content of all pending chunks. -/
import WriteProof

namespace Windows

-- Both a failure and a stalled write have count zero. Once the explicit
-- replies run out, the positive global limit alone bounds the next write.
def SuccessfulWrites (cfg : Scenario) : Prop :=
  0 < cfg.writeLimit ∧ cfg.failAfter = none ∧ ∀ w ∈ cfg.writes, 0 < w.count

private theorem reply_positive (cfg : Scenario) (written calls n : Nat)
    (good : SuccessfulWrites cfg) (pos : 0 < n) :
    0 < (writeReply cfg written calls n).count := by
  obtain ⟨limit, budget, replies⟩ := good
  unfold writeReply
  cases h : cfg.writes[calls]? with
  | none =>
    rw [budget]
    exact Nat.lt_min.mpr ⟨pos, limit⟩
  | some w =>
    have cap := replies w (List.mem_of_getElem? h)
    cases w with
    | failure => exact False.elim (Nat.lt_irrefl 0 cap)
    | limit k =>
      rw [budget]
      exact Nat.lt_min.mpr ⟨pos, Nat.lt_min.mpr ⟨limit, cap⟩⟩

theorem writeOutput_success (cfg : Scenario) (out : List Nat) (calls : Nat)
    (rows : List (List Nat)) (good : SuccessfulWrites cfg) :
    writeOutput cfg out calls rows = out ++ rows.flatten := by
  cases rows with
  | nil => simp [writeOutput]
  | cons row rest =>
    let w := writeReply cfg out.length calls row.length
    have pos : 0 < row.length → 0 < w.count := reply_positive cfg _ _ _ good
    rw [writeOutput, writeOutput_success cfg (out ++ row.take w.count) (calls+1)
      (remainingWrites row rest w) good, List.append_assoc, List.flatten_cons]
    unfold remainingWrites
    split
    · rw [List.flatten_cons, ← List.append_assoc (row.take w.count), List.take_append_drop]
    · have full : row.length ≤ w.count := by omega
      rw [List.take_of_length_le full]
termination_by workLeft rows
decreasing_by exact progress _ _ _

theorem successful_writes_of_graph {file : Option Image} {rows : List (List Nat)}
    {frames : List WriteFrame} (ok : graphOk file rows frames = true) (cfg : Scenario)
    (good : SuccessfulWrites cfg) :
    Checks file cfg ⟨rows.flatten, 0, [], []⟩ := by
  have run := writes_of_graph ok cfg
  rw [writeOutput_success cfg [] 0 rows good, List.nil_append] at run
  exact run

example : writeOutput {writeLimit := 1} [1] 3 [[2, 3], [], [4]] = [1, 2, 3, 4] := by
  rw [writeOutput_success _ _ _ _ (by simp [SuccessfulWrites])]
  rfl

example : writeOutput {writeLimit := 2, writes := [.limit 1, .limit 3]} [] 0
    [[1, 2, 3, 4], [5, 6]] = [1, 2, 3, 4, 5, 6] := by
  rw [writeOutput_success _ _ _ _ (by simp [SuccessfulWrites, Write.count])]
  rfl

end Windows
