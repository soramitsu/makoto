import DataScalarExamples
import DataGoalAlone

/-! A closed scalar claim needs no premises. A comparison stored in
    a Boolean local can discharge the corresponding equivalence in
    the contract if the exact comparison occurs in the hypotheses. -/
namespace Makoto.S1.Raw.Full.Goal.ScalarReplay
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

def reflects (facts : List Term) : Term → Bool
  | .bin .iff (.bin .eq x (.node .Bool (.bool true) .nil)) pred =>
    decide (.bin .eq x (.test false pred) ∈ facts) ||
      decide (.bin .eq x (.test true pred) ∈ facts)
  | _ => false

def check (g : Obligation) : Bool :=
  (ExampleGoals.Scalar.evaluate g.claim).any (·.truth) || reflects g.hyps g.claim

variable [Meaning] {p : Schema.Program} {g : Obligation}

theorem reflected {facts : List Term} {claim : Term} {ρ : Valuation}
    (ok : reflects facts claim = true) (holds : ∀ t ∈ facts, t.holds p ρ) : claim.holds p ρ := by
  unfold reflects at ok
  split at ok <;> try contradiction
  rename_i x pred
  have given : ∃ q, .bin .eq x (.test q pred) ∈ facts := by
    simp only [Bool.or_eq_true,decide_eq_true_eq] at ok
    exact ok.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨q,mem⟩ := given
  have eq := holds _ mem
  rw [Term.holdsEq,Term.valTest] at eq
  rw [Term.holdsIff,Term.holdsEq,eq]
  exact judgedYes

theorem valid (ok : check g = true) : g.Valid p := by
  intro ρ _ hs
  rcases Bool.or_eq_true_iff.mp ok with closed | agree
  · cases found : ExampleGoals.Scalar.evaluate g.claim with
    | none => simp [found] at closed
    | some x => exact (ExampleGoals.Scalar.agrees (p := p) (ρ := ρ) found).2.mpr (by simpa [found] using closed)
  · exact reflected agree hs

def replay : Package.Replay Unit where
  check _ := check
  sound := valid

def checked (p : Schema.Program) (f : Func) : Bool :=
  Static.function p f && !f.mayDiverge && (goals p f).any (·.all check)

def Settled (p : Schema.Program) (i : Nat) (f : Func) (code : Raw.Block) : Prop :=
  (∃ gs, goals p f = some gs ∧ ∀ g ∈ gs, g.Valid p) ∧
  ∀ args, Static.Admissible p f args → Requires p f args →
    (∀ b n, Clean (Promises p f args) (enter p i args b n)) ∧
    ∃ steps, ∀ b : Raw.Budget, 0 < b.depth → steps ≤ b.steps →
      ∀ n, Raw.rank b (⟨Raw.start Raw.machine i code,[],0⟩ : Raw.Config Raw.Window) < n →
        ∃ out, enter p i args b n = .success out ∧ Promises p f args out.memory out.value

theorem settled {f : Func} {i : Nat} {code : Raw.Block} (idx : p.fns[i]? = some f)
    (body : f.body = some code) (ok : checked p f = true) : Settled p i f code := by
  obtain ⟨both,closed⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨fine,finite⟩ := Bool.and_eq_true_iff.mp both
  cases made : goals p f with
  | none => simp [made] at closed
  | some gs =>
    simp only [made,Option.any_some,List.all_eq_true] at closed
    have proved : ∀ g ∈ gs, g.Valid p := fun g mem => valid (closed g mem)
    exact ⟨⟨gs,made,proved⟩,fun _ args pre =>
      ⟨fun _ _ => safeAlone fine idx body made (fun g mem _ => proved g mem) args pre,
        totalAlone fine idx body made proved (by simpa using finite) args pre⟩⟩

end Makoto.S1.Raw.Full.Goal.ScalarReplay
