import ControlRun
import ReadExecution

namespace Windows

-- Neither the input prefix nor the allocation controls can change the
-- output of an already determined sequence of chunks.
theorem writeOutput_withWrites (trigger cfg : Scenario) (out : List Nat) (calls : Nat)
    (rows : List (List Nat)) :
    writeOutput (withWrites trigger cfg) out calls rows = writeOutput cfg out calls rows := by
  cases rows with
  | nil => simp [writeOutput]
  | cons row rest =>
    let w := writeReply cfg out.length calls row.length
    have same : writeReply (withWrites trigger cfg) out.length calls row.length = w := rfl
    conv => lhs; rw [writeOutput, same]
    conv => rhs; rw [writeOutput]
    exact writeOutput_withWrites trigger cfg (out ++ row.take w.count) (calls+1)
      (remainingWrites row rest w)
termination_by workLeft rows
decreasing_by exact progress _ _ _

-- The input prefix executed with the symbolic error must reach the exact root
-- of the checked stderr table. The error code is never enumerated.
theorem fatal_of_quiet {file : Option Image} {p : Image} {get : Nat → WriteFrame} {size : Nat}
    (prior : List Input) (link : file = some p)
    (reached : ∀ e : Nat, e % 2^32 ≠ 38 → e % 2^32 ≠ 109 →
      quietRun {p with scenario := {input := prior ++ [Input.error (e % 2^32)]}}
        (initial p) 4096 = some (.inr (get 0).state))
    (empty : (get 0).state.err = []) (pending : (get 0).pending = [readFailure.err])
    (positive : 0 < size) (closed : Covered file [] get size 0 size)
    (cfg : Scenario) (e : Fin (2^32)) (h38 : e.val ≠ 38) (h109 : e.val ≠ 109) (tail : List Input) :
    Checks file {cfg with input := prior ++ (Input.error e.val :: tail)}
      ⟨[], 1, writeOutput cfg [] 0 [readFailure.err], []⟩ := by
  specialize reached e.val
  rw [Nat.mod_eq_of_lt e.isLt] at reached
  let trigger := {cfg with input := prior ++ [Input.error e.val]}
  have step := quiet_sound (p := {p with scenario := {input := trigger.input}})
    trigger rfl (reached h38 h109)
  have root : diagnosticRoot file trigger readFailure.err (get 0) = true := by
    simp only [link, diagnosticRoot, Option.any_some, decide_eq_true_eq]
    exact ⟨step, empty, pending⟩
  have h := diagnostic_of_graph root positive closed cfg
  dsimp only at h
  rw [writeOutput_withWrites] at h
  simpa only [withWrites, trigger, List.append_assoc, List.cons_append, List.nil_append]
    using h.append tail

def octetObservation (cfg : Scenario) (first : ReadEvent) :=
  match first.value 77 with
  | none => (⟨[], 1, writeOutput cfg [] 0 [readFailure.err], []⟩ : Observation)
  | some n => octetResult first.input (some n)

theorem octet_controls {file : Option Image}
    (success : ∀ (cfg : Scenario) (first : ReadEvent) (tail : List Input), first.value 77 ≠ none →
      Checks file {cfg with input := first.input :: tail} (octetResult first.input (first.value 77)))
    (failure : ∀ (cfg : Scenario) (e : Fin (2^32)), e.val ≠ 38 → e.val ≠ 109 → ∀ tail : List Input,
      Checks file {cfg with input := .error e.val :: tail}
        ⟨[], 1, writeOutput cfg [] 0 [readFailure.err], []⟩)
    (cfg : Scenario) (first : ReadEvent) (tail : List Input) :
    Checks file {cfg with input := first.input :: tail} (octetObservation cfg first) := by
  unfold octetObservation
  cases h : first.value 77 with
  | some n =>
    have ok := success cfg first tail (by simp [h])
    rw [h] at ok
    exact ok
  | none =>
    cases first with
    | eof | byte => contradiction
    | error e =>
      simp only [ReadEvent.value] at h
      split at h
      · contradiction
      · rename_i bad
        exact failure cfg e (fun h => bad (.inl h)) (fun h => bad (.inr h)) tail

end Windows
