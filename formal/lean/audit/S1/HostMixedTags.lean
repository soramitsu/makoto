import HostMixedLabels

/-! Retain the distinction between the logical obligation class
    and Ukehi's displayed refinement label. Sources are the lock rule
    in crates/ukehi/src/symex.rs and spec_fn and example in
    crates/ukehi/src/enumerate.rs. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Ukehi
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

abbrev Question := SpecQuestions.Question
abbrev Row := Nat × List Question

def word : Class → String
  | .overflow => "overflow" | .divZero => "div_zero" | .shift => "shift" | .bounds => "bounds"
  | .variant => "variant" | .unreachable => "unreachable" | .postcondition => "postcondition"
  | .precondition => "precondition" | .invariantEntry => "invariant_entry"
  | .invariantPreserved => "invariant_preserved" | .termination => "termination"
  | .specWf => "spec_wf" | .assertion => "assert" | .lemmaLaw => "lemma_law"

def draft (q : Question) : Draft :=
  ((q.obligation.site,if q.refinement then "refinement" else word q.obligation.cls),
   .obligation q.obligation)

def outcome (r : ExampleGoals.Kind × Term) : Draft :=
  let cls := match r.1 with
    | .specWf => "spec_wf"
    | .refinement => "refinement"
    | .example => "example"
  ((none,cls),.example r.2)

def tags (p : Schema.Program) (f : Func) : Option (List Question) :=
  match HostQuestions.goals p f with
  | some rows => some <| rows.map fun g => ⟨g,ThreadQuestions.lockDemand g⟩
  | none => (PairQuestions.goals p f).map fun rows => rows.map fun r => ⟨r.goal,r.refined⟩

def decorate (p : Schema.Program) (x : Func × Nat) : Option Row :=
  (tags p x.1).map fun qs => (x.2,qs)

def strip (r : Row) := (r.1,r.2.map SpecQuestions.Question.obligation)

theorem projection (p : Schema.Program) (x : Func × Nat) :
    (decorate p x).map strip = issued p x := by
  unfold decorate tags issued EchoProgram.picked
  cases HostQuestions.goals p x.1 with
  | some rows => simp [strip,Function.comp_def]
  | none =>
    cases PairQuestions.goals p x.1 <;> simp [strip,Function.comp_def]

variable {p : Schema.Program} {xs : List (Func × Nat)} {rs : List Row}

theorem erased (gen : xs.mapM (decorate p) = some rs) :
    xs.mapM (issued p) = some (rs.map strip) := by
  induction xs generalizing rs with
  | nil =>
    cases Option.some.inj gen
    rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at gen
    obtain ⟨r,first,rest,more,rfl⟩ := gen
    simp [List.mapM_cons,← projection,first,ih more]

theorem atSlot (gen : xs.mapM (decorate p) = some rs) :
    rs.length = xs.length ∧ ∀ (n : Nat) f i, xs[n]? = some (f,i) →
      ∃ qs, rs[n]? = some (i,qs) ∧ tags p f = some qs := by
  induction xs generalizing rs with
  | nil =>
    cases Option.some.inj gen
    simp
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at gen
    obtain ⟨r,first,rest,more,rfl⟩ := gen
    obtain ⟨len,hit⟩ := ih more
    refine ⟨by simp [len],fun n f i here => ?_⟩
    cases n with
    | zero =>
      cases Option.some.inj here
      obtain ⟨qs,ok,rfl⟩ := Option.map_eq_some_iff.mp first
      exact ⟨qs,rfl,ok⟩
    | succ j => exact hit j _ _ here

#print axioms projection
#print axioms erased
#print axioms atSlot
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Ukehi
