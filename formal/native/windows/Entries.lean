import Prefix

namespace Windows

-- A failed PE parse or incomplete execution cannot satisfy an entry theorem.
def Checks (file : Option Image) (cfg : Scenario) (goal : Observation) : Prop :=
  ∃ p, file = some p ∧ Refines { p with scenario := cfg } goal

def observe (file : Option Image) (cfg : Scenario) : Option Observation := do
  let image ← file
  let p := { image with scenario := cfg }
  run p 4096 (initial p)

theorem checks_of_observe {file : Option Image} {cfg : Scenario} {goal : Observation}
    (h : observe file cfg = some goal) : Checks file cfg goal := by
  cases file with
  | none => contradiction
  | some p => exact ⟨p, rfl, of_run (n := 4096) h⟩

def steps (file : Option Image) (cfg : Scenario) : Except String Nat := do
  let some image := file | .error "PE refused"
  let p := { image with scenario := cfg }
  traceLength p (initial p) 4096

def nextByte (b : Nat) : Observation := ⟨[], (b + 1) % 256, [], []⟩

private def observeByte (file : Option Image) (b : Nat) : Option Observation :=
  file.bind fun p => resume {p with scenario := {}} [.byte b] 4096 (initial p)

private theorem observeByte_eq (file : Option Image) (b : Nat) :
    observeByte file b = observe file {input := [.byte b]} := by
  cases file with
  | none => rfl
  | some p => exact resume_eq {p with scenario := {}} [.byte b] 4096 (initial p)

-- Split the domain into blocks so kernel rechecking has bounded live memory.
def checkBlock (file : Option Image) (base : Nat) : Nat → Bool
  | 0 => true
  | n+1 => checkBlock file base n &&
    decide (observeByte file (base+n) = some (nextByte (base+n)))

theorem block_sound {file : Option Image} {base count : Nat} (h : checkBlock file base count = true)
    {b : Nat} (lo : base ≤ b) (hi : b < base + count) :
    Checks file { input := [.byte b] } (nextByte b) := by
  induction count with
  | zero => omega
  | succ n ih =>
    simp only [checkBlock, observeByte_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases last : b = base + n
    · subst b
      exact checks_of_observe h.2
    · exact ih h.1 (by omega)

def Covers (file : Option Image) (base size : Nat) : Prop :=
  ∀ b : Nat, base ≤ b → b < base + size →
    Checks file { input := [.byte b] } (nextByte b)

theorem covers_block {file : Option Image} {base size : Nat}
    (h : checkBlock file base size = true) : Covers file base size :=
  fun _ lo hi => block_sound h lo hi

theorem join {file : Option Image} {base size : Nat}
    (l : Covers file base size) (r : Covers file (base+size) size) : Covers file base (size+size) := by
  intro b lo hi
  by_cases h : b < base+size
  · exact l b lo h
  · exact r b (by omega) (by omega)

-- An accepted trace cannot have read beyond the supplied events. Extending
-- that trace's input preserves each transition, even on an error path.
def Image.appendInput (p : Image) (tail : List Input) : Image :=
  { p with scenario := { p.scenario with input := p.scenario.input ++ tail } }

private theorem external_append {p : Image} {s : State} {api : API} {r : Result}
    (ok : external p s api = some r) (tail : List Input) :
    external (p.appendInput tail) s api = some r := by
  unfold external at *
  split at ok
  · rename_i h
    rw [if_pos h]
    cases hx : p.scenario.input[s.consumed]? with
    | none => simp [hx] at ok
    | some x =>
      have lt : s.consumed < p.scenario.input.length := by
        apply Nat.lt_of_not_ge
        intro h'
        rw [List.getElem?_eq_none (by omega)] at hx
        contradiction
      change (p.scenario.input ++ tail)[s.consumed]?.bind _ = _
      rw [List.getElem?_append_left lt]
      exact ok
  · rename_i h
    rw [if_neg h]
    exact ok

theorem step_append {p : Image} {s : State} {r : Result} (ok : step p s = some r)
    (tail : List Input) : step (p.appendInput tail) s = some r := by
  cases h : s.pc <;> simp only [step, h] at ok ⊢
  all_goals first | contradiction | exact ok | exact external_append ok tail

theorem Checks.append {file : Option Image} {cfg : Scenario} {obs : Observation}
    (checked : Checks file cfg obs) (tail : List Input) :
    Checks file { cfg with input := cfg.input ++ tail } obs := by
  obtain ⟨p, eq, done, _⟩ := checked
  have extend {q : Image} {s : State} {o : Observation} (h : Finishes q s o) :
      Finishes (q.appendInput tail) s o := by
    induction h with
    | exit ok => exact .exit (step_append ok tail)
    | next ok _ ih => exact .next (step_append ok tail) ih
  exact ⟨p, eq, extend done, fun _ other => unique other (extend done)⟩

def fromStream (input : List (Fin 256)) : Scenario :=
  { input := input.map (fun b => .byte b.val) ++ [.eof] }

def expectedStream (input : List (Fin 256)) : Observation :=
  match input with
  | [] => ⟨[], 77, [], []⟩
  | b :: _ => nextByte b.val

theorem all_streams {file : Option Image}
    (eof : Checks file { input := [.eof] } ⟨[], 77, [], []⟩)
    (bytes : ∀ b : Nat, b < 256 → Checks file { input := [.byte b] } (nextByte b)) :
    ∀ input, Checks file (fromStream input) (expectedStream input) := by
  intro input
  cases input with
  | nil => exact eof
  | cons b tail => exact (bytes b.val b.isLt).append (fromStream tail).input

end Windows
