/- Each entry proof uses its own module for the linked bytes and checked
   frames. The driver checks these five types against the same PE. -/
import ReadControl

namespace Windows

def allocMessage : List Nat :=
  [115, 99, 114, 97, 116, 99, 104, 95, 98, 121, 116, 101, 115, 32, 97, 108,
   108, 111, 99, 97, 116, 105, 111, 110, 32, 102, 97, 105, 108, 101, 100, 10]

def failedRead (cfg : Scenario) : Observation :=
  ⟨[], 1, writeOutput cfg [] 0 [readFailure.err], []⟩

def failedAlloc (cfg : Scenario) (live : List Nat) : Observation :=
  ⟨[], 1, writeOutput cfg [] 0 [allocMessage], live⟩

def PairSuccess (file : Option Image) : Prop :=
  ∀ (cfg : Scenario) (a b : ReadEvent) (tail : List Input) {x y : Nat},
    a.value 23 = some x → b.value 7 = some y → (!failsAt cfg 0 && !failsAt cfg 1) = true →
    Checks file {cfg with input := a.input :: b.input :: tail} ⟨[], (x + 256 - y) % 256, [], []⟩

def FirstReadFailure (file : Option Image) : Prop :=
  ∀ (cfg : Scenario) (e : Fin (2^32)), e.val ≠ 38 → e.val ≠ 109 → ∀ tail : List Input,
    Checks file {cfg with input := .error e.val :: tail} (failedRead cfg)

def SecondReadFailure (file : Option Image) : Prop :=
  ∀ (cfg : Scenario) (a : ReadEvent) (e : Fin (2^32)) (tail : List Input),
    a.value 23 ≠ none → e.val ≠ 38 → e.val ≠ 109 →
    Checks file {cfg with input := a.input :: .error e.val :: tail} (failedRead cfg)

def FirstAllocFailure (file : Option Image) : Prop :=
  ∀ (cfg : Scenario) (a b : ReadEvent) (tail : List Input),
    a.value 23 ≠ none → b.value 7 ≠ none → failsAt cfg 0 = true →
    Checks file {cfg with input := a.input :: b.input :: tail} (failedAlloc cfg [])

def SecondAllocFailure (file : Option Image) : Prop :=
  ∀ (cfg : Scenario) (a b : ReadEvent) (tail : List Input),
    a.value 23 ≠ none → b.value 7 ≠ none → failsAt cfg 0 = false → failsAt cfg 1 = true →
    Checks file {cfg with input := a.input :: b.input :: tail} (failedAlloc cfg [4])

def pairObservation (cfg : Scenario) (a b : ReadEvent) : Observation :=
  match a.value 23, b.value 7 with
  | some x, some y =>
    if failsAt cfg 0 then failedAlloc cfg []
    else if failsAt cfg 1 then failedAlloc cfg [4]
    else ⟨[], (x + 256 - y) % 256, [], []⟩
  | _, _ => failedRead cfg

private theorem fatal_event {a : ReadEvent} {fallback : Nat} (h : a.value fallback = none) :
    ∃ e : Fin (2^32), a.input = .error e.val ∧ e.val ≠ 38 ∧ e.val ≠ 109 := by
  cases a with
  | byte | eof => contradiction
  | error e =>
    simp only [ReadEvent.value] at h
    split at h
    · contradiction
    · rename_i bad
      exact ⟨e, rfl, fun h => bad (.inl h), fun h => bad (.inr h)⟩

theorem pair_controls {file : Option Image} (ok : PairSuccess file)
    (r1 : FirstReadFailure file) (r2 : SecondReadFailure file)
    (f1 : FirstAllocFailure file) (f2 : SecondAllocFailure file)
    (cfg : Scenario) (a b : ReadEvent) (tail : List Input) :
    Checks file {cfg with input := a.input :: b.input :: tail} (pairObservation cfg a b) := by
  unfold pairObservation
  cases ha : a.value 23 with
  | none =>
    obtain ⟨e, event, h38, h109⟩ := fatal_event ha
    rw [event]
    exact r1 cfg e h38 h109 (b.input :: tail)
  | some x =>
    cases hb : b.value 7 with
    | none =>
      obtain ⟨e, event, h38, h109⟩ := fatal_event hb
      rw [event]
      exact r2 cfg a e tail (by simp [ha]) h38 h109
    | some y =>
      cases h₁ : failsAt cfg 0
      · cases h₂ : failsAt cfg 1
        · exact ok cfg a b tail ha hb (by simp [h₁, h₂])
        · exact f2 cfg a b tail (by simp [ha]) (by simp [hb]) h₁ h₂
      · exact f1 cfg a b tail (by simp [ha]) (by simp [hb]) h₁

end Windows
