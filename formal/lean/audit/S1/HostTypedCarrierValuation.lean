import DataGoalModel
import DataSpecQuestions

/-! Use the specification carrier for sequence declarations but keep
    the original logical name. Consequently no new variable can alias
    a previously bound slice with the same numeric identifier. -/
namespace Makoto.S1.Raw.Full.Goal.Carriers
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {n : Nat} {xs : List Var} {v : Var} {ρ : Valuation} {d : Image}

def carrier : Ty → Ty
  | .Seq t => .Slice t
  | ty => ty

theorem declaration (v : Var) : carrier v.ty = (SpecQuestions.binder v).ty := by
  obtain ⟨id,t,r⟩ := v
  cases t <;> rfl

def valuation (p : Schema.Program) (n : Nat) : Valuation
  | .bound _ => .unit
  | .free _ t => (zero p n (carrier t)).getD .unit

def accepted (p : Schema.Program) (n : Nat) (xs : List Var) :=
  xs.all fun v => (zero p n (carrier v.ty)).isSome

def Admits (p : Schema.Program) (xs : List Var) (ρ : Valuation) : Prop :=
  ∀ v ∈ xs, Fit p false (SpecQuestions.binder v).ty (ρ v.name)

theorem inhabited (ok : accepted p n xs = true) : Admits p xs (valuation p n) := by
  intro v mem
  obtain ⟨d,found⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp ok v mem)
  rw [← declaration]
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  simpa only [Var.name,valuation,found,Option.getD_some] using zeroFit found

theorem assign (ok : Admits p xs ρ) (given : Fit p false (carrier v.ty) d) :
    Admits p xs (ρ.with v.name d) := by
  intro w mem
  by_cases same : w.name = v.name
  · have ty := (Name.free.inj same).2
    rw [← declaration,ty,Valuation.with,if_pos same]
    exact given
  rw [Valuation.with,if_neg same]
  exact ok w mem

/-- Every value in each carrier is attainable. No uniqueness of
    numerical identifiers or default value for a sequence is assumed. -/
theorem every (ok : accepted p n xs = true) (v : Var) (d : Image) :
    Fit p false (SpecQuestions.binder v).ty d →
      ∃ ρ, Admits p xs ρ ∧ ρ v.name = d := by
  rw [← declaration]
  intro given
  exact ⟨_,assign (inhabited ok) given,by simp [Valuation.with]⟩

theorem sequence (ok : accepted p n xs = true) (v : Var) {t : Ty}
    (kind : v.ty = .Seq t) (ys : List Image) (all : ∀ y ∈ ys, Fit p false t y) :
    ∃ ρ, Admits p xs ρ ∧ ρ v.name = .node .list ys := by
  apply every ok
  rw [← declaration,kind,carrier]
  exact .slice (by intro impossible; cases impossible) all

#print axioms declaration
#print axioms inhabited
#print axioms assign
#print axioms every
#print axioms sequence
end Makoto.S1.Raw.Full.Goal.Carriers
