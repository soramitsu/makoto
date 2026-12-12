import PatchGraph
import PatchRoot
import ReadControl

namespace Windows

-- The index bound counts the allowed allocations before WriteFile.
-- The saved input slots may differ from the zero-byte reference run.
def PairReached (p : Image) (frame : WriteFrame) (cut limit : Nat)
    (which : Option Nat) (a b : Input) : Prop :=
  ∃ value, checkedRun true limit {p with scenario := {input := [a,b], failAllocationAt := which}}
    (initial p) 4096 = some (.inr (patch cut value frame.state))

theorem pair_diagnostic {file : Option Image} {p : Image} {cut limit size : Nat}
    {get : Nat → WriteFrame} {message live : List Nat} {trigger : Scenario}
    {a b : Input} {which : Option Nat}
    (link : file = some p)
    (root : diagnosticRoot file trigger message (get 0) = true)
    (positive : 0 < size) (closed : Covered file live get size 0 size)
    (stable : StableRange p live cut get 0 size)
    (reached : PairReached p (get 0) cut limit which a b)
    (cfg : Scenario) (tail : List Input)
    (agrees : ∀ i, i < limit → failsAt cfg i = (which == some i)) :
    Checks file {cfg with input := a :: b :: tail}
      ⟨[], 1, writeOutput cfg [] 0 [message], live⟩ := by
  obtain ⟨value, reached⟩ := reached
  have safe := patch_covered link closed stable value
  let actual := {cfg with input := [a,b]}
  have h := checked_sound actual reached ⟨fun _ => rfl, agrees⟩
  have start : diagnosticRoot file actual message (patchFrame cut value (get 0)) = true := by
    simp only [link, diagnosticRoot, Option.any_some, decide_eq_true_eq] at root ⊢
    exact ⟨h, root.2⟩
  have finish := diagnostic_of_graph (get := fun i => patchFrame cut value (get i))
    start positive safe cfg
  dsimp only at finish
  rw [writeOutput_withWrites] at finish
  exact finish.append tail

-- Successful reads have four concrete path families. Keep the two
-- end-of-file error codes distinct from an explicit EOF event.
theorem read_passes {fallback : Nat} {P : Input → Prop}
    (eof : P .eof) (byte : ∀ n : Nat, P (.byte (n % 256)))
    (handle : P (.error 38)) (pipe : P (.error 109))
    (event : ReadEvent) (ok : event.value fallback ≠ none) : P event.input := by
  cases event with
  | eof => exact eof
  | byte b => simpa only [Nat.mod_eq_of_lt b.isLt] using byte b.val
  | error e =>
    simp only [ReadEvent.value, ReadEvent.input] at ok ⊢
    split at ok
    · rename_i h
      rcases h with h | h
      · rw [h]; exact handle
      · rw [h]; exact pipe
    · contradiction

theorem first_fails (cfg : Scenario) (fail : failsAt cfg 0 = true) :
    ∀ i : Nat, i < 1 → failsAt cfg i = (some 0 == some i) := by
  intro i bound
  have : i = 0 := by omega
  subst i
  exact fail

theorem second_fails (cfg : Scenario) (ok : failsAt cfg 0 = false) (fail : failsAt cfg 1 = true) :
    ∀ i : Nat, i < 2 → failsAt cfg i = (some 1 == some i) := by
  intro i bound
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · exact ok
  · exact fail

end Windows
