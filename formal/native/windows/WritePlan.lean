import WriteGraph
namespace Windows

-- Even a zero-progress response consumes one entire chunk.
def workLeft (rows : List (List Nat)) := rows.flatten.length + rows.length

theorem progress (row : List Nat) (rest : List (List Nat)) (w : Write) :
    workLeft (remainingWrites row rest w) < workLeft (row :: rest) := by
  unfold remainingWrites
  split <;> simp only [workLeft, List.flatten_cons, List.length_append, List.length_cons,
    List.length_drop] <;> omega

-- Specification of one fwrite loop per chunk. Successful calls emit a
-- prefix. A failure or zero progress ends only the current loop.
def writeOutput (cfg : Scenario) (out : List Nat) (calls : Nat) :
    List (List Nat) → List Nat
  | [] => out
  | row :: rest =>
    let w := writeReply cfg out.length calls row.length
    writeOutput cfg (out ++ row.take w.count) (calls + 1) (remainingWrites row rest w)
termination_by rows => workLeft rows
decreasing_by exact progress _ _ _

theorem reply_mem (cfg : Scenario) (written calls n : Nat) :
    writeReply cfg written calls n ∈ writeResponses n := by
  have good (a : Nat) : Write.limit (min n a) ∈ writeResponses n :=
    List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_left _ _)), rfl⟩)
  have fail : Write.failure ∈ writeResponses n := List.mem_cons_self
  unfold writeReply
  cases cfg.writes[calls]? with
  | none =>
    cases cfg.failAfter with
    | none => exact good _
    | some budget =>
      simp only
      split <;> first | exact good _ | exact fail
  | some w =>
    cases w with
    | failure => exact fail
    | limit k =>
      cases cfg.failAfter with
      | none => exact good _
      | some budget =>
        simp only
        split <;> first | exact good _ | exact fail

theorem edge_mem {α β : Type} {f : α → Option β} {xs : List α} {ys : List β} {x : α}
    (ok : xs.mapM f = some ys) (mem : x ∈ xs) : ∃ y, f x = some y ∧ y ∈ ys := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    cases ha : f a with
    | none => simp [ha] at ok
    | some b =>
      cases ht : xs.mapM f with
      | none => simp [ha, ht] at ok
      | some bs =>
        simp [ha, ht] at ok
        subst ys
        rcases List.mem_cons.mp mem with h|h
        · subst x
          exact ⟨b, ha, List.mem_cons_self⟩
        · obtain ⟨y, eq, hy⟩ := ih ht h
          exact ⟨y, eq, List.mem_cons_of_mem _ hy⟩
end Windows
