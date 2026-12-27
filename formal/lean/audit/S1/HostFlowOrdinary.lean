import HostFlowPositions
import HostQuestionRangeStep

/-! Non-branching local operations in the host machine and its symbolic walk. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f : Func} {i : Nat} {k : StmtKind} {obs : Machine.Obs}

def plain : StmtKind → Bool
  | .Let .. | .Assign .. | .Drop .. | .BoundsCheck .. | .VariantCheck .. | .Ghost .. => true
  | _ => false

def localOp : StmtKind → Bool
  | .RangeCheck ⟨_,[]⟩ lo hi _ _ => stays lo && stays hi
  | k => plain k

/-- The only additional rejection at this point is the caller's view check. -/
theorem ordinary (idx : p.fns[i]? = some f) (kind : localOp k = true)
    (s : Store) (b : Raw.Budget) (input : Calls.Oracle) (w : Effects.World) (rs : Machine.Tape obs) :
    Machine.perform p ⟨Calls.boot f i s b input,w,rs⟩ k = .error .invalid ∨
    Machine.perform p ⟨Calls.boot f i s b input,w,rs⟩ k =
      match Calls.inside f s k with
      | .error e => .error e
      | .ok d => .ok ⟨⟨Calls.boot f i d.data b input,w,rs⟩,d.advice,d.result⟩ := by
  have unmarked : Machine.marked p k = false := by
    cases k <;> first | rfl | contradiction
  simp only [Machine.perform,unmarked,Bool.false_eq_true,↓reduceIte,
    Calls.perform,Calls.boot,idx,Full.must,Full.require]
  by_cases allow : ((Calls.touched k).all fun l => !(Calls.viewsOf f).contains l) = true
  · right
    simp only [allow,↓reduceIte]
    cases k <;> try contradiction
    all_goals
      simp only [Bind.bind,Except.bind]
      generalize Calls.inside f s _ = x
      cases x <;> rfl
  · left
    simp only [allow]
    rfl

theorem plainGoal {entry : List (Option Term)} {original : Option Func}
    {site n : Nat} {sp : Schema.Span} {vers : List Nat} {σ : Sym} {o : Goal.Out}
    (kind : plain k = true)
    (ok : HostQuestions.stmt p f entry original ⟨k,site,sp⟩ n vers σ = some o) :
    σ.low n = true ∧ Goal.simple p f entry site n vers σ k = some o := by
  rw [HostQuestions.stmt] at ok
  split at ok
  · rename_i low
    refine ⟨low,?_⟩
    cases k <;> first | contradiction | simpa only [HostQuestions.action,Goal.action] using ok
  · contradiction

theorem localFacts [Meaning] {entry : List (Option Term)} {site m : Nat} {sp : Schema.Span}
    {vers : List Nat} {σ : Sym} {a : Goal.Out} {s : Store} {ℓ : Nat → Nat} {ρ : Valuation}
    (kind : localOp k = true)
    (step : HostQuestions.stmt p f entry none ⟨k,site,sp⟩ m vers σ = some a)
    (first : Goal.Sound p true a.goals) (model : Goal.Holds p f ℓ ρ σ s) :
    (∀ e, Calls.inside f s k = .error e → ¬Static.Named e) ∧
    ∀ d, Calls.inside f s k = .ok d → typed p f d.data = true → d.result = none ∧ a.exits = [] ∧
      plan p d.advice ⟨k,site,sp⟩ = atom d.advice ∧
      ∃ τ ρ', a.next = some τ ∧ Agree m ρ ρ' ∧ Holds p f ℓ ρ' τ d.data := by
  by_cases simple : plain k = true
  · obtain ⟨low,made⟩ := plainGoal simple step
    exact Goal.simples made first low model
  cases k <;> try contradiction
  rename_i q lo hi l h
  obtain ⟨r,proj⟩ := q
  cases proj <;> try contradiction
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp kind
  rw [HostQuestions.stmt] at step
  split at step <;> try contradiction
  rename_i low
  rw [HostQuestions.action] at step
  obtain ⟨safe,go⟩ := HostQuestions.rangeStep step left right first low model
  refine ⟨safe,fun d ran _ => ?_⟩
  obtain ⟨ret,exits,_,plan',τ,ρ',next,agree,holds,_⟩ := go d ran
  exact ⟨ret,exits,plan' sp,τ,ρ',next,agree,holds⟩

end Makoto.S1.HostLive.StaticFlow.Sequence
