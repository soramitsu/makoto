import audit.NativeProof.DescentSymbols

namespace NativeProof.Descent

inductive GuardKey
  | compare (op : Relation) (a b : Nat)
  | neg (g : GuardKey)
  | both (a b : GuardKey)
  | other (value : Prop)

def GuardKey.interpret (value : Nat → Int) : GuardKey → Guard
  | .compare op a b => .compare op (value a) (value b)
  | .neg a => .neg (a.interpret value)
  | .both a b => .both (a.interpret value) (b.interpret value)
  | .other p => .other p

def guardFacts : GuardKey → Bool → List IndexedFact
  | .compare op a b, truth =>
    let (rel, swap) := normalize op truth
    [if swap then ⟨rel, b, a⟩ else ⟨rel, a, b⟩]
  | .neg g, truth => guardFacts g (!truth)
  | .both a b, true => guardFacts a true ++ guardFacts b true
  | .both _ _, false | .other _, _ => []

theorem guardFacts_sound (v : Nat → Int) (g : GuardKey) (truth : Bool)
    (h : hasTruth (g.interpret v).meaning truth) : ∀ f ∈ guardFacts g truth, f.valid v := by
  induction g generalizing truth with
  | compare op a b =>
    intro f hf
    simp only [guardFacts, List.mem_singleton] at hf
    subst f
    have checked := normalize_sound op (v a) (v b) truth h
    refine ⟨⟨op, truth, by cases op <;> cases truth <;> rfl⟩, ?_⟩
    cases op <;> cases truth <;> simpa [normalize, Fact.valid, fact] using checked
  | neg g ih =>
    apply ih
    cases truth <;> simp [hasTruth, GuardKey.interpret, Guard.meaning] at * <;> assumption
  | both a b ia ib =>
    cases truth with
    | false => simp [guardFacts]
    | true =>
      intro f hf
      rcases List.mem_append.mp hf with ha | hb
      · exact ia true h.1 f ha
      · exact ib true h.2 f hb
  | other p => simp [guardFacts]

def Table.scoped (t : Table) (g : GuardKey) (truth : Bool) :=
  { t with facts := t.facts ++ guardFacts g truth }

theorem scope_sound {t : Table} {v seq} (model : Interprets t v seq) (g : GuardKey) (truth : Bool)
    (h : hasTruth (g.interpret v).meaning truth) : Interprets (t.scoped g truth) v seq :=
  {model with
    facts := by
      intro f hf
      rcases List.mem_append.mp hf with outer | inner
      · exact model.facts _ outer
      · exact guardFacts_sound v g truth h _ inner}

/-- Every node represents work that the term walk must finish before admitting
the declaration. A conditional's guard may itself contain a recursive call. A
strict let contributes both its RHS and its scoped body to a sequential node. -/
inductive Walk
  | empty
  | site (call : Call)
  | pair (a b : Walk)
  | ite (guardWork : Walk) (test : GuardKey) (onTrue onFalse : Walk)

def Walk.check (t : Table) : Walk → Bool
  | .empty => true
  | .site call => t.acceptsCall call
  | .pair a b => a.check t && b.check t
  | .ite w g a b => w.check t && a.check (t.scoped g trueScope) && b.check (t.scoped g falseScope)

inductive Reach (v : Nat → Int) (call : Call) : Walk → Prop
  | here : Reach v call (.site call)
  | first (h : Reach v call a) : Reach v call (.pair a b)
  | second (h : Reach v call b) : Reach v call (.pair a b)
  | cond (h : Reach v call w) : Reach v call (.ite w g a b)
  | yes (chosen : (g.interpret v).meaning) (h : Reach v call a) : Reach v call (.ite w g a b)
  | no (chosen : ¬(g.interpret v).meaning) (h : Reach v call b) : Reach v call (.ite w g a b)

theorem walk_decreases {t : Table} {v seq} (model : Interprets t v seq) {tree call}
    (checked : Walk.check t tree = true) (reached : Reach v call tree) :
    ((measures v seq call).2 + 1).toNat < ((measures v seq call).1 + 1).toNat := by
  induction reached generalizing t with
  | here => exact call_decreases model _ checked
  | first _ ih =>
    simp only [Walk.check, Bool.and_eq_true] at checked
    exact ih model checked.1
  | second _ ih =>
    simp only [Walk.check, Bool.and_eq_true] at checked
    exact ih model checked.2
  | cond _ ih =>
    simp only [Walk.check, Bool.and_eq_true] at checked
    exact ih model checked.1.1
  | yes chosen _ ih =>
    simp only [Walk.check, Bool.and_eq_true] at checked
    exact ih (scope_sound model _ true chosen) checked.1.2
  | no chosen _ ih =>
    simp only [Walk.check, Bool.and_eq_true] at checked
    exact ih (scope_sound model _ false chosen) checked.2

theorem calls_wellFounded {α : Type} (rank : α → Nat) (edge : α → α → Prop)
    (decreases : ∀ child parent, edge child parent → rank child < rank parent) : WellFounded edge :=
  Subrelation.wf (fun h => decreases _ _ h) (measure rank).wf

end NativeProof.Descent
