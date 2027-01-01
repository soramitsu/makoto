import audit.NativeProof.BranchGoalSource

namespace NativeProof.BranchGoal

abbrev Holds (ps : List Prop) := ∀ p ∈ ps, p

/-- After the definedness walk, a plain assertion snapshots the state into a
draft, then appends the claim as a fact for later statements. The draft of a
closed test also takes the reached states of the test as a fact. In every
other function that list is empty. -/
def assertion (before states : List Prop) (claim : Prop) : Prop :=
  Holds (if snapshotFirst then before ++ states else before ++ states ++ [claim]) → claim

/-- The facts of the statements behind the assertion. -/
def retained (before states : List Prop) (claim : Prop) : List Prop :=
  (if dropStates then before else before ++ states) ++ [claim]

/-- The states of a closed test do not outlive their draft. -/
theorem retained_exactly (before states : List Prop) (claim : Prop) :
    retained before states claim = before ++ [claim] := by
  simp [retained, dropStates]

theorem after_assert_in (before states : List Prop) (claim : Prop) (entered : Holds before)
    (reached : Holds states) (checked : assertion before states claim) :
    Holds (retained before states claim) := by
  rw [retained_exactly]
  intro p member
  rcases List.mem_append.mp member with previous | last
  · exact entered p previous
  · refine List.mem_singleton.mp last ▸ checked ?_
    simp only [snapshotFirst, ↓reduceIte]
    intro q known
    exact (List.mem_append.mp known).elim (entered q) (reached q)

/-- Without states of a closed test the draft needs no further premise. -/
theorem after_assert (before : List Prop) (claim : Prop) (entered : Holds before)
    (checked : assertion before [] claim) : Holds (before ++ [claim]) :=
  retained_exactly before [] claim ▸ after_assert_in before [] claim entered (by simp [Holds]) checked

def test (condition branch : Bool) : Prop :=
  if branch then condition = true else condition = !elseMatchesFalse

theorem taken (condition branch : Bool) : test condition branch ↔ condition = branch := by
  cases condition <;> cases branch <;> simp [test, elseMatchesFalse]

/-- The caller expansion uses an inner executor. Only the ordinary
execution raises the callee's own drafts. -/
def raises (inModel : Bool) : Bool := if skipModelDrafts then !inModel else inModel

theorem raises_exactly (inModel : Bool) : raises inModel = true ↔ inModel = false := by
  simp [raises, skipModelDrafts]

/-- At a join, the list of observations retained for future congruence
comes from before the split. An observation unique to one branch cannot
be used on a path through a different branch. -/
def observations (incoming first : List α) : List α :=
  if incomingOnly then incoming else first

theorem observations_dominate (incoming first : List α) :
    observations incoming first = incoming := by
  simp [observations, incomingOnly]

/-- Model the reserved origin by `true`. Guarding an arm must commute with
discarding symbolic facts for a witness using any ordinary selector. -/
def guardFact (c : Prop) (h : Bool × Prop) : Bool × Prop :=
  (if preserveModelOrigin then h.1 else !h.1, if guardFacts then c → h.2 else c ∧ h.2)

theorem guard_erases (c : Prop) (hs : List (Bool × Prop)) :
    ((hs.map (guardFact c)).filter fun h => !h.1) =
      (hs.filter fun h => !h.1).map fun h => (false, c → h.2) := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    rcases h with ⟨tag, p⟩
    cases tag <;> simp [guardFact, preserveModelOrigin, guardFacts, ih]

structure Arm (V : Type) where
  guard : Prop
  facts : List Prop
  mark : Nat
  localValue : Nat → Option V

def learns (a : Arm V) : Prop :=
  ∀ h ∈ a.facts.drop a.mark, if guardFacts then a.guard → h else a.guard ∧ h

def joined (normal : List (Arm V)) : Prop :=
  (if someArm then ∃ a ∈ normal, a.guard else ∀ a ∈ normal, a.guard) ∧
  ∀ a ∈ normal, learns a

/-- Only normal successors participate. For an execution taking one
exclusive surviving arm, its postcondition entails every guarded join fact.
The statement includes arbitrary switch arity and arbitrary fact marks. -/
theorem path_facts (normal : List (Arm V)) (chosen : Arm V) (member : chosen ∈ normal)
    (ran : chosen.guard) (exclusive : ∀ a ∈ normal, a.guard → a = chosen)
    (learned : Holds chosen.facts) : joined normal := by
  simp only [joined, someArm, ↓reduceIte, learns, guardFacts]
  refine ⟨⟨chosen,member,ran⟩, ?_⟩
  intro a ha h hh g
  obtain rfl := exclusive a ha g
  exact learned h (List.mem_of_mem_drop hh)

def values (key : Nat) : List (Arm V) → Option (List V)
  | [] => some []
  | a :: rest => do return (← a.localValue key) :: (← values key rest)

private theorem aligned (arms : List (Arm V)) (vs : List V) (key : Nat) (ok : values key arms = some vs) :
    ∀ pair ∈ arms.zip vs, pair.1.localValue key = some pair.2 := by
  induction arms generalizing vs with
  | nil => simp
  | cons a arms ih =>
    cases hx : a.localValue key <;> simp [values, hx] at ok
    cases tail : values key arms <;> simp [tail] at ok
    subst vs
    intro p hp
    rcases List.mem_cons.mp hp with h | h
    · exact h ▸ hx
    · exact ih _ tail p h

def phiFacts (assigned : V) (pairs : List (Arm V × V)) :=
  ∀ p ∈ pairs, if guardJoins then p.1.guard → assigned = p.2 else p.1.guard ∧ assigned = p.2

/-- An initialized join local has one observed value per surviving arm.
Assigning the actual branch's value to the fresh SSA version satisfies all
the emitted equations, including those for the branches that did not run. -/
theorem path_local (normal : List (Arm V)) (chosen : Arm V) (key : Nat) (vs : List V) (actual : V)
    (initialized : values key normal = some vs)
    (reaches : ∀ a ∈ normal, a.guard → a = chosen) (localOk : chosen.localValue key = some actual) :
    phiFacts actual (normal.zip vs) := by
  intro p hp
  simp only [guardJoins, ↓reduceIte]
  intro takenArm
  have selected := reaches p.1 (List.of_mem_zip hp).1 takenArm
  have value := aligned normal vs key initialized p hp
  simpa [selected, localOk] using value

end NativeProof.BranchGoal
