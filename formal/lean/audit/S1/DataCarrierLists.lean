import DataCarrierSource

/-! Replace all declared sequences at once, while keeping the
    existing assignment for every other name, even at the same index. -/
namespace Makoto.S1.Raw.Full.Goal.Carriers.Live
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi

def replaceLists (ρ : Valuation) (f : Name → List Image) : Valuation
  | x@(.free _ (.Seq _)) => .node .list (f x)
  | x => ρ x

def Types (p : Schema.Program) (xs : List Var) (f : Name → List Image) :=
  ∀ v ∈ xs, ∀ t, v.ty = .Seq t → ∀ x ∈ f v.name, Fit p false t x

variable {p : Schema.Program} {xs : List Var} {ρ : Valuation}
    {f : Name → List Image} {v : Var} {ty : Schema.Ty}

theorem lists (kind : v.ty = .Seq ty) :
    replaceLists ρ f v.name = .node .list (f v.name) := by
  simp [Var.name,kind,replaceLists]

theorem other (ok : regular v = true) : replaceLists ρ f v.name = ρ v.name := by
  simp only [regular,decide_eq_true_eq] at ok
  unfold Var.name
  cases h : v.ty <;> try rfl
  simp [h,carrier] at ok

theorem together (input : Admits p xs ρ) (typed : Types p xs f) :
    Admits p xs (replaceLists ρ f) := by
  intro x mem
  by_cases ok : regular x = true
  · rw [other ok]
    exact input x mem
  have seq : ∃ t, x.ty = .Seq t := by
    unfold regular at ok
    cases h : x.ty <;> simp [h,carrier] at ok ⊢
  obtain ⟨t,kind⟩ := seq
  rw [← declaration,lists kind,kind,carrier]
  exact .slice (by intro bad; cases bad) (typed x mem t kind)

theorem simultaneous (typed : Types p xs f) :
    ∀ ρ, Admits p xs ρ → ∃ σ, Admits p xs σ ∧
      (∀ v ∈ xs, ∀ t, v.ty = .Seq t → σ v.name = .node .list (f v.name)) ∧
      (∀ v ∈ xs, regular v = true → σ v.name = ρ v.name) := by
  intro base given
  exact ⟨_,together given typed,fun _ _ _ => lists,fun _ _ => other⟩

#print axioms lists
#print axioms other
#print axioms together
#print axioms simultaneous
end Makoto.S1.Raw.Full.Goal.Carriers.Live
