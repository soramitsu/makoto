import DiagnosticProof

namespace Windows

def failsAt (cfg : Scenario) (n : Nat) := cfg.allocationFails || cfg.failAllocationAt == some n

def Agrees (reads : Bool) (limit : Nat) (cfg base : Scenario) : Prop :=
  (reads = true → cfg.input = base.input) ∧ ∀ i, i < limit → failsAt cfg i = failsAt base i

-- Stop at the first write. Reject reads unless the two inputs agree,
-- and reject allocations beyond the attempts for which agreement is known.
def allowedStep (reads : Bool) (limit : Nat) (s : State) : Bool :=
  match s.pc with
  | .api .writeFile => false
  | .api .readFile => reads
  | .api .heapAlloc => decide (s.allocationAttempts < limit)
  | _ => true

def checkedRun (reads : Bool) (limit : Nat) (p : Image) (s : State) : Nat → Option Result
  | 0 => none
  | n+1 =>
    if s.pc = .api .writeFile then some (.inr s)
    else if allowedStep reads limit s then
      match step p s with
      | some (.inl o) => some (.inl o)
      | some (.inr t) => checkedRun reads limit p t n
      | none => none
    else none

private theorem alloc_call (p : Image) (cfg : Scenario) (s : State)
    (agree : failsAt cfg s.allocationAttempts = failsAt p.scenario s.allocationAttempts) :
    external {p with scenario := cfg} s .heapAlloc = external p s .heapAlloc := by
  have flag : (({p with scenario := cfg} : Image).withoutInput.scenario.allocationFails ||
      ({p with scenario := cfg} : Image).withoutInput.scenario.failAllocationAt == some s.allocationAttempts)
      = (p.withoutInput.scenario.allocationFails ||
      p.withoutInput.scenario.failAllocationAt == some s.allocationAttempts) := agree
  simp only [external, externalCall, flag]
  rfl

private theorem controlled_step {reads : Bool} {limit : Nat} (p : Image) (cfg : Scenario) (s : State) (r : Result)
    (agree : Agrees reads limit cfg p.scenario)
    (ok : allowedStep reads limit s = true) (stepOk : step p s = some r) :
    step {p with scenario := cfg} s = some r := by
  cases h : s.pc <;> simp only [step, h, allowedStep] at stepOk ok ⊢
  case image va =>
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at stepOk ⊢
    obtain ⟨u, guard, i, code, t, done, rfl⟩ := stepOk
    refine ⟨u, guard, i, code, t, ?_, rfl⟩
    simpa only [State.prepend, List.nil_append, Nat.zero_add] using
      execute_prepend p.withoutInput {cfg with input := []} s t i [] 0 done
  case api api =>
    cases api
    case heapAlloc =>
      rw [alloc_call p cfg s (agree.2 _ (of_decide_eq_true ok))]
      exact stepOk
    case readFile =>
      simp only [external, if_true, agree.1 ok]
      exact stepOk
    all_goals first | contradiction | exact stepOk
  all_goals contradiction

theorem checked_sound {reads : Bool} {limit : Nat} {p : Image} {s : State} {n : Nat} {r : Result}
    (cfg : Scenario) (run : checkedRun reads limit p s n = some r)
    (agree : Agrees reads limit cfg p.scenario) :
    match (generalizing := false) r with
    | .inl o => Finishes {p with scenario := cfg} s o
    | .inr t => beforeWrite {p with scenario := cfg} s n = some t := by
  induction n generalizing s with
  | zero => contradiction
  | succ n ih =>
    unfold checkedRun at run
    split at run
    · rename_i write
      cases run
      simp [beforeWrite, write]
    · rename_i other
      split at run
      · rename_i valid
        split at run
        · rename_i o next
          cases run
          exact .exit (controlled_step p cfg s _ agree valid next)
        · rename_i t next
          have same := controlled_step p cfg s _ agree valid next
          have h := ih run
          cases r with
          | inl o => exact .next same h
          | inr u => simp only [beforeWrite, if_neg other, same]; exact h
        · contradiction
      · contradiction

def allocCheck (file : Option Image) (cfg : Scenario) (r : Result) : Bool :=
  file.any fun p => decide (checkedRun false 1 {p with scenario := cfg} (initial p) 4096 = some r)

def workspaceResult (message : List Nat) (cfg : Scenario) : Observation :=
  if failsAt cfg 0 then ⟨[], 1, writeOutput cfg [] 0 [message], []⟩ else ⟨[], 36, [], []⟩

theorem workspace_of_graph {file : Option Image} {get : Nat → WriteFrame} {size : Nat}
    {message : List Nat}
    (root : diagnosticRoot file {failAllocationAt := some 0} message (get 0) = true)
    (success : allocCheck file {} (.inl ⟨[], 36, [], []⟩) = true)
    (failure : allocCheck file {failAllocationAt := some 0} (.inr (get 0).state) = true)
    (positive : 0 < size) (closed : Covered file [] get size 0 size)
    (cfg : Scenario) : Checks file cfg (workspaceResult message cfg) := by
  cases file with
  | none => contradiction
  | some p =>
    simp only [allocCheck, Option.any_some, decide_eq_true_eq] at success failure
    unfold workspaceResult
    split
    · rename_i bad
      have agree : Agrees false 1 cfg {failAllocationAt := some 0} := by
        refine ⟨by simp, fun i hi => ?_⟩
        have : i = 0 := by omega
        subst i
        exact bad
      have reached := checked_sound cfg failure agree
      have actual : diagnosticRoot (some p) cfg message (get 0) = true := by
        simp only [diagnosticRoot, Option.any_some, decide_eq_true_eq] at root ⊢
        exact ⟨reached, root.2⟩
      exact diagnostic_of_graph actual positive closed cfg
    · rename_i good
      have agree : Agrees false 1 cfg {} := by
        refine ⟨by simp, fun i hi => ?_⟩
        have : i = 0 := by omega
        subst i
        exact Bool.eq_false_iff.mpr good
      have h := checked_sound cfg success agree
      exact ⟨p, rfl, h, fun _ other => unique other h⟩

-- If no allocations were reached, even the first allocation may be
-- configured to fail. The only relevant part of the scenario is the tape.
abbrev quietRun := checkedRun true 0

theorem quiet_sound {p : Image} {s : State} {n : Nat} {r : Result}
    (cfg : Scenario) (same : cfg.input = p.scenario.input)
    (run : quietRun p s n = some r) :
    match (generalizing := false) r with
    | .inl o => Finishes {p with scenario := cfg} s o
    | .inr t => beforeWrite {p with scenario := cfg} s n = some t :=
  checked_sound cfg run ⟨fun _ => same, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem quiet_checks {file : Option Image} {p : Image} {cfg : Scenario} {goal : Observation}
    (link : file = some p)
    (ok : quietRun {p with scenario := {input := cfg.input}} (initial p) 4096 = some (.inl goal)) :
    Checks file cfg goal := by
  have h := quiet_sound (p := {p with scenario := {input := cfg.input}}) cfg rfl ok
  exact ⟨p, link, h, fun _ other => unique other h⟩

end Windows
