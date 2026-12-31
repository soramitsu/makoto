import HostTypedMeaningLiteral
import DataErasedMeaning

/-! A path condition licenses a complete application to a guarded
    declaration. Compare the value and proposition projections together,
    including applications in hypotheses. Implications and conditionals
    pass the relevant test only to the branch in which it is known. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Transfer
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

abbrev Rules := List (Term × Term)
abbrev Inputs := List Term

def leaf (t : Term) := Erased.mentions (fun _ => false) t

def allowed (rules : Rules) (hs : Inputs) (t : Term) :=
  rules.any fun (c,u) => decide (c ∈ hs ∧ t = u)

def review (rules : Rules) : Nat → Inputs → Term → Bool
  | 0,_,_ => false
  | n+1,hs,t => match t with
  | .bin op a b => review rules n hs a && review rules n (if op = .imp then a::hs else hs) b
  | .not a => review rules n hs a
  | .ite c a b =>
    review rules n hs c && review rules n (c::hs) a && review rules n (.not c::hs) b
  | .app 0 (.cons a (.cons b .nil)) =>
    review rules n hs a && review rules n hs b
  | .app 1 args => closed args || allowed rules hs (.app 1 args)
  | u => leaf u

noncomputable abbrev guarded (p : Program) := interpretation p .total

def Match (p : Program) (m : Meaning) (ρ : Valuation) (t : Term) : Prop :=
  @Term.sem m p t ρ = @Term.sem (guarded p) p t ρ

def Given (p : Program) (ρ : Valuation) (hs : Inputs) :=
  ∀ t ∈ hs, @Term.holds (guarded p) p t ρ

def Ready (p : Program) (m : Meaning) (ρ : Valuation) (rules : Rules) :=
  ∀ c u, (c,u) ∈ rules → @Term.holds (guarded p) p c ρ → Match p m ρ u

variable {p : Program} {m : Meaning} {ρ : Valuation}
    {rules : Rules} {hs : Inputs} {a b c t : Term}

theorem independent (ok : leaf t = true) : Match p m ρ t :=
  Erased.sameTerm (S := fun _ => false) (fun _ bad => by contradiction) ok ρ

theorem givenCons (all : Given p ρ hs) (yes : @Term.holds (guarded p) p t ρ) :
    Given p ρ (t::hs) := by
  intro u inside
  rcases List.mem_cons.mp inside with rfl | mem
  · exact yes
  exact all u mem

theorem conditional (test : Match p m ρ c)
    (left : @Term.holds (guarded p) p c ρ → Match p m ρ a)
    (right : @Term.holds (guarded p) p (.not c) ρ → Match p m ρ b) :
    Match p m ρ (.ite c a b) := by
  unfold Match at *
  simp only [Term.sem]
  rw [test]
  split
  · rename_i yes
    rw [left yes]
  · rename_i no
    rw [right (by simpa only [Term.holds,Term.sem] using no)]

theorem binary {op : Op} (first : Match p m ρ a)
    (second : (op = .imp → @Term.holds (guarded p) p a ρ) → Match p m ρ b) :
    Match p m ρ (.bin op a b) := by
  unfold Match at *
  by_cases conditional : op = .imp
  · subst op
    simp only [Term.sem,first,numeric]
    by_cases h : @Term.holds (guarded p) p a ρ
    · rw [second (fun _ => h)]
    unfold Term.holds at h
    simp only [h,false_implies]
  simp only [Term.sem,first,second (fun h => False.elim (conditional h))]

theorem add (defs : workspace p = true) (law : Follows p m)
    (one : Match p m ρ a) (two : Match p m ρ b) :
    Match p m ρ (.app 0 (.cons a (.cons b .nil))) := by
  have inside : 0 < p.specFns.length :=
    Nat.lt_trans Nat.zero_lt_one
      (List.getElem?_eq_some_iff.mp (workspaceDomain defs).choose_spec.choose_spec.1).choose
  unfold Match at *
  simp only [Term.sem,one,two,Image.childrenNode]
  obtain ⟨val,truth⟩ := agrees (t := .total) defs law 0
    [(@Term.sem (guarded p) p a ρ).1,(@Term.sem (guarded p) p b ρ).1] inside ⟨_,_,rfl⟩
  exact Prod.ext val (propext truth)

theorem checked (defs : workspace p = true) (law : Follows p m) (ready : Ready p m ρ rules)
    {n : Nat} (ok : review rules n hs t = true) (all : Given p ρ hs) :
    Match p m ρ t := by
  induction n generalizing t hs with
  | zero => contradiction
  | succ n ih =>
    rw [review.eq_def] at ok
    dsimp only at ok
    split at ok
    · obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
      apply binary (ih left all)
      intro cond
      apply ih right
      split
      · exact givenCons all (cond (by assumption))
      exact all
    · have inner := ih ok all
      unfold Match at *
      simp only [Term.sem,inner]
    · obtain ⟨first,right⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨test,left⟩ := Bool.and_eq_true_iff.mp first
      exact conditional (ih test all) (fun yes => ih left (givenCons all yes))
        (fun no => ih right (givenCons all no))
    · obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ok
      exact add defs law (ih one all) (ih two all)
    · rcases Bool.or_eq_true_iff.mp ok with fixed | ok
      · exact literalAgrees defs law fixed
      simp only [allowed,List.any_eq_true,Prod.exists,decide_eq_true_eq] at ok
      obtain ⟨c,u,mem,present,eq⟩ := ok
      exact eq.symm ▸ ready c u mem (all c present)
    exact independent ok

#print axioms conditional
#print axioms binary
#print axioms checked
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Transfer
