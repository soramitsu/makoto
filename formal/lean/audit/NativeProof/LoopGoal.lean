import audit.NativeProof.LoopGoalSource
import audit.NativeProof.BranchGoal
import audit.NativeProof.Measure

namespace NativeProof.LoopGoal

open BranchGoal (Holds)

/-- Each invariant may use the preceding proved clauses at the same site. -/
def obligations (before : Bool) (facts : List Prop) : List Prop → Prop
  | [] => True
  | p :: ps =>
    (Holds (if before then facts else facts ++ [p]) → p) ∧ obligations before (facts ++ [p]) ps

private theorem checkedClauses (facts ps : List Prop) (ok : obligations true facts ps)
    (holds : Holds facts) : Holds ps := by
  induction ps generalizing facts with
  | nil => simp [Holds]
  | cons p ps ih =>
    have hp := ok.1 holds
    have more : Holds (facts ++ [p]) := by
      intro q mem
      rcases List.mem_append.mp mem with hf | last
      · exact holds q hf
      · exact List.mem_singleton.mp last ▸ hp
    exact List.forall_mem_cons.mpr ⟨hp, ih _ ok.2 more⟩

structure Loop (S : Type) where
  head : S → Option (Bool × S)
  body : S → Option S
  invariants : S → List Prop
  arity : Nat
  measure : S → Nat → Int

/-- Head and body evaluation here are complete executions of their blocks.
A none result completes the enclosing function. The normal exit carries
the state after evaluating the false head. -/
inductive Execution (l : Loop S) : S → Option S → Prop where
  | headReturn (h : l.head s = none) : Execution l s none
  | exit (h : l.head s = some (false, out)) : Execution l s (some out)
  | bodyReturn (h : l.head s = some (true, mid)) (b : l.body mid = none) : Execution l s none
  | again (h : l.head s = some (true, mid)) (b : l.body mid = some next) :
      Execution l next out → Execution l s out

def descending (l : Loop S) (old new : S) : Prop :=
  if newFirst then Measure.claim l.arity (l.measure new) (l.measure old)
  else Measure.claim l.arity (l.measure old) (l.measure new)

/-- The context handed to each obligation is interpreted at one source
execution. Entry facts and the symbolic head/body transfer are premises. -/
structure Checked (l : Loop S) (start : S) where
  entryFacts : List Prop
  entryHolds : Holds entryFacts
  entry : obligations entryBefore entryFacts (l.invariants start)
  backFacts : S → S → List Prop
  transfer : ∀ s mid new, Holds (l.invariants s) →
    l.head s = some (backTrue, mid) → l.body mid = some new → Holds (backFacts s new)
  preserve : ∀ s mid new, Holds (l.invariants s) →
    l.head s = some (backTrue, mid) → l.body mid = some new →
    obligations backBefore (backFacts s new) (l.invariants new)
  rank : ∀ s mid new, Holds (l.invariants s) →
    l.head s = some (backTrue, mid) → l.body mid = some new →
    Holds (backFacts s new) → Holds (l.invariants new) → descending l s new

def exitFacts (l : Loop S) (out : S) := ∃ s, Holds (l.invariants s) ∧ l.head s = some (!exitFalse, out)

/-- The total loop fragment has an ordinary back edge and no explicit breaks.
Partial functions do not supply the rank premise. The separate break exit join
is outside this model. Checked entry, preserved clauses and the emitted decrease imply that
the loop finishes. A normal successor satisfies the generated exit facts.
No fixed bound on the number of iterations or clauses is required. -/
theorem terminates (l : Loop S) (start : S) (valid : Checked l start) :
    ∃ out, Execution l start out ∧ ∀ final, out = some final → exitFacts l final := by
  have entry : Holds (l.invariants start) :=
    checkedClauses _ _ (by simpa [entryBefore] using valid.entry) valid.entryHolds
  have finish (s : S) : Holds (l.invariants s) →
      ∃ out, Execution l s out ∧ ∀ final, out = some final → exitFacts l final := by
    induction s using (Measure.calls_wellFounded l.arity l.measure).induction with
    | h s ih =>
      intro established
      cases hh : l.head s with
      | none => exact ⟨none, .headReturn hh, by simp⟩
      | some pair =>
        obtain ⟨condition, mid⟩ := pair
        cases condition with
        | false =>
          refine ⟨some mid, .exit hh, ?_⟩
          rintro final ⟨⟩
          exact ⟨s, established, by simpa [exitFalse] using hh⟩
        | true =>
          cases hb : l.body mid with
          | none => exact ⟨none, .bodyReturn hh hb, by simp⟩
          | some next =>
            have edge : l.head s = some (backTrue, mid) := by simpa [backTrue] using hh
            have facts := valid.transfer _ _ _ established edge hb
            have retained := checkedClauses _ _ (by simpa [backBefore] using valid.preserve _ _ _ established edge hb) facts
            have decrease := valid.rank _ _ _ established edge hb facts retained
            obtain ⟨out, run, exits⟩ := ih next (by simpa [descending, newFirst] using decrease) retained
            exact ⟨out, .again hh hb run, exits⟩
  exact finish start entry

end NativeProof.LoopGoal
