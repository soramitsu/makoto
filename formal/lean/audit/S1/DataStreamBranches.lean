import DataStreamPromises

/-! A small sufficient check for generated formulas about integer
    bounds. Option tags render as a choice between 1 and 0. Inspect
    both branches of each choice, never assuming a guard or a value
    for the reader. Unsupported obligations remain open. -/
namespace Makoto.S1.Raw.Full.Calls.Series.Source
open Schema Goal HostLive
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5100000

def each (accept : Int → Bool) : Term → Bool
  | .int x => accept x
  | .ite _ a b => each accept a && each accept b
  | _ => false

def both (accept : Int → Int → Bool) (a b : Term) : Bool :=
  each (fun i => each (accept i) b) a

def sufficient : Term → Bool
  | .bin .le a b => both (fun i j => decide (i ≤ j)) a b
  | .bin .lt a b => both (fun i j => decide (i < j)) a b
  | .bin .ge a b => both (fun i j => decide (j ≤ i)) a b
  | .bin .gt a b => both (fun i j => decide (j < i)) a b
  | .bin .and a b => sufficient a && sufficient b
  | .bin .or a b => sufficient a || sufficient b
  | .bin .eq a b => decide (a = b)
  | .prop x => x
  | _ => false

def solved : Ukehi.Claim → Bool
  | .obligation g => sufficient g.claim
  | .example a => sufficient a

def check (bs : List UInt8) : Option (Schema.Program × Plan × Packet) := do
  let (p,q,t) ← inspect bs
  guard ((published t).all solved)
  return (p,q,t)

variable {p : Schema.Program} {a b : Term} {bs : List UInt8} {q : Plan} {t : Packet}

section
variable [Meaning] (p : Schema.Program) (ρ : Valuation)

theorem cover {accept : Int → Bool} (ok : each accept a = true) :
    accept (a.val p ρ).num = true := by
  fun_induction each accept a
  case case1 => exact ok
  case case2 left right =>
    rw [Bool.and_eq_true] at ok
    rw [Term.valIte]
    split
    · exact left ok.1
    · exact right ok.2
  all_goals contradiction

theorem product {accept : Int → Int → Bool} (ok : both accept a b = true) :
    accept (a.val p ρ).num (b.val p ρ).num = true := by
  unfold both at ok
  exact cover p ρ (cover p ρ ok)

theorem truth (ok : sufficient a = true) : a.holds p ρ := by
  fun_induction sufficient a
  case case1 => rw [Term.holdsLe]; exact of_decide_eq_true (product p ρ ok)
  case case2 => rw [Term.holdsLt]; exact of_decide_eq_true (product p ρ ok)
  case case3 => rw [Term.holdsGe]; exact of_decide_eq_true (product p ρ ok)
  case case4 => rw [Term.holdsGt]; exact of_decide_eq_true (product p ρ ok)
  case case5 x y =>
    rw [Bool.and_eq_true] at ok
    exact ⟨x ok.1,y ok.2⟩
  case case6 x y => exact Or.imp x y (Bool.or_eq_true_iff.mp ok)
  case case7 => rw [Term.holdsEq,of_decide_eq_true ok]
  case case8 => exact ok
  all_goals contradiction

end

theorem verified (ok : check bs = some (p,q,t)) :
    inspect bs = some (p,q,t) ∧ Generated.AllGoals p t := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq,Prod.exists,guarded,List.all_eq_true] at ok
  obtain ⟨_,_,_,run,_,all,rfl,rfl,rfl⟩ := ok
  refine ⟨run,?_⟩
  intro m _ g mem
  letI : Meaning := m
  cases g with
  | obligation g => exact fun ρ _ _ => truth _ ρ (all _ mem)
  | «example» a => exact fun ρ => truth _ ρ (all _ mem)

/-- All program and semantic premises discharged by one check on bytes. -/
theorem certified (ok : check bs = some (p,q,t)) :
    (∀ r, Represents bs r ↔ r = p) ∧ generate p = some t ∧
    (∃ m, Follows p m) ∧ Generated.AllGoals p t ∧ Packages p ∧
    ∀ drivers, Coverage.Transcript.Certified bs p drivers := by
  obtain ⟨run,goals⟩ := verified ok
  obtain ⟨unique,gen,model,_,correct⟩ := generated run
  exact ⟨unique,gen,model,goals,correct goals⟩

#print axioms cover
#print axioms product
#print axioms truth
#print axioms verified
#print axioms certified
end Makoto.S1.Raw.Full.Calls.Series.Source
