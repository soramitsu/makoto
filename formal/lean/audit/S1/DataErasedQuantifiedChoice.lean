import DataErasedForall

/-! In a quantified proof, split an exhaustive Boolean match into two
    paths. A trailing wildcard is legal. Both arms are retained, including
    their original proof sites and their definedness obligations. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Quantified
open Schema Universal
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 8192

abbrev Script := List GhostStmt

/-- The pair is ordered by truth, independently of the arm order.
    No branch is dropped or duplicated. -/
def choose : List GhostArm → Option (Script × Script)
  | [⟨.Bool true,a⟩,⟨.Bool false,b⟩]
  | [⟨.Bool true,a⟩,⟨.Wildcard,b⟩] => some (a,b)
  | [⟨.Bool false,b⟩,⟨.Bool true,a⟩]
  | [⟨.Bool false,b⟩,⟨.Wildcard,a⟩] => some (a,b)
  | _ => none

def splitOn (c : Spec) (arms : List GhostArm) : Option (Script × Script) :=
  if c.ty = .Bool then choose arms else none

def lower (c : Spec) (arms : List GhostArm) : GhostKind :=
  match splitOn c arms with
  | some (a,b) => .If c a b
  | none => .Match c arms

/-- Source selection uses the first matching pattern. -/
inductive First (value : Image) : List GhostArm → Script → Prop where
  | here {pat : SpecPattern} {xs : List GhostArm} {steps : Script}
      (hit : Matches .Bool value pat) : First value (⟨pat,steps⟩ :: xs) steps
  | later {pat : SpecPattern} {xs : List GhostArm} {steps target : Script}
      (skip : ¬ Matches .Bool value pat) (rest : First value xs target) :
      First value (⟨pat,steps⟩ :: xs) target

variable {c : Spec} {a b : Script} {arms : List GhostArm}

theorem both (ok : splitOn c arms = some (a,b)) :
    c.ty = .Bool ∧ First (.bool true) arms a ∧ First (.bool false) arms b := by
  unfold splitOn at ok
  split at ok
  · refine ⟨by assumption,?_⟩
    unfold choose at ok
    split at ok <;> try contradiction
    all_goals cases ok
    · exact ⟨.here rfl,.later (by simp [Matches]) (.here rfl)⟩
    · exact ⟨.here rfl,.later (by simp [Matches]) (.here trivial)⟩
    · exact ⟨.later (by simp [Matches]) (.here rfl),.here rfl⟩
    · exact ⟨.later (by simp [Matches]) (.here trivial),.here rfl⟩
  contradiction

variable {p : Program} {σ : Sym} {E : Env} {S : Scope} {under : Recur}
    {site : Nat} {sp : Span} {tail : Script} {d : Added}

theorem refused (bad : splitOn c arms = none) :
    gather p under σ E (⟨lower c arms,site,sp⟩ :: tail) S = none := by
  simp only [lower,bad,gather]

/-- The old proof walker refuses any unlowered match. The new one
    emits the exact definedness goals and both sets of branch goals,
    followed by the continuation under a guarded join. -/
theorem obligations (ok : splitOn c arms = some (a,b))
    (made : gather p under σ E (⟨lower c arms,site,sp⟩ :: tail) S = some d) :
    gather p under σ E (⟨.Match c arms,site,sp⟩ :: tail) S = none ∧
    ∃ ds t left right rest, defined p E S c = some ds ∧ render p E true c = some t ∧
      gather p under σ E a (S.assume [t]) = some left ∧
      gather p under σ E b (S.assume [t.not]) = some right ∧
      gather p under σ E tail (S.assume (merge t left right)) = some rest ∧
      d = Added.append ⟨merge t left right,σ.duties (some site) ds ++ left.goals ++ right.goals⟩ rest := by
  simp only [lower,ok,gather,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at made
  obtain ⟨ds,defd,t,test,l,yes,r,no,k,rest,rfl⟩ := made
  exact ⟨by simp only [gather],ds,t,l,r,k,defd,test,yes,no,rest,rfl⟩

variable [Meaning] {ρ : Valuation} {v : View} {total : Bool}

/-- Under an actual Boolean value the selected arm is checked under
    the corresponding rendered test. Its facts hold in the opened
    valuation with no assumption about the unselected arm. -/
theorem branch (calls : Reliable p under) (ready : Ready p ρ E S v)
    (ok : splitOn c arms = some (a,b)) (value : Bool) (input : mean p v c = .bool value)
    (made : gather p under σ E (⟨lower c arms,site,sp⟩ :: tail) S = some d)
    (valid : Sound p total d.goals) :
    ∃ t proof arm, render p E true c = some t ∧ First (mean p v c) arms arm ∧
      gather p under σ E arm (S.assume [if value then t else t.not]) = some proof ∧
      (∀ g ∈ proof.goals, g ∈ d.goals) ∧ ∀ x ∈ proof.facts, x.holds p ρ := by
  obtain ⟨_,_,t,l,r,k,_,test,yes,no,_,rfl⟩ := obligations ok made
  have trueTest := renders c ready.shown test
  simp only [Right,if_true,input,Image.yes] at trueTest
  have pair := (both ok).2
  rw [input]
  cases value
  · have hit : t.not.holds p ρ := Term.holdsNot.mpr (fun h => by cases trueTest.mp h)
    exact ⟨t,r,b,test,pair.2,no,fun _ mem => List.mem_append_left _ (List.mem_append_right _ mem),
      gathered calls (ready.learn hit) no valid.left.right⟩
  · have hit : t.holds p ρ := trueTest.mpr rfl
    exact ⟨t,l,a,test,pair.1,yes,
      fun _ mem => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mem)),
      gathered calls (ready.learn hit) yes valid.left.left.right⟩

#print axioms both
#print axioms refused
#print axioms obligations
#print axioms branch
end Makoto.S1.Raw.Full.Goal.Erased.Quantified
