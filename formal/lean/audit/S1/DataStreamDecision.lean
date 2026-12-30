import DataStreamBranches

/-! Specialize conditional integer expressions using the facts of the
    current verification condition. A Boolean equality may come from a
    branch test or from constructing the Option under that test. -/
namespace Makoto.S1.Raw.Full.Calls.Series.Control
open Schema Goal HostLive
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5100000

def bitTerm (b : Bool) : Term := if b then .yes else .no

def fromNode (subject : Term) (expected : Bool) (fact : Term) : Bool :=
  match subject, fact with
  | .isSome x, .bin .eq y (.node _ l _) =>
    decide (x = y ∧ expected = decide (l = Goal.Label.some))
  | _,_ => false

def support (subject : Term) (expected : Bool) (fact : Term) : Bool :=
  decide (fact = subject.eq (bitTerm expected)) || fromNode subject expected fact

def choice (hs : List Term) : Term → Option Bool
  | .bin .eq a (.node .Bool (.bool b) .nil) =>
    if hs.any (support a b) then some true
    else if hs.any (support a (!b)) then some false
    else none
  | _ => none

/-- Rewrite only data terms with integer literal arms. Logical truth
    as well as the data value must be preserved, even when the term
    is buried in an expression of mixed sort. -/
def reduce (hs : List Term) : Term → Term
  | .bin op a b => .bin op (reduce hs a) (reduce hs b)
  | .ite c (.int a) (.int b) =>
    match choice hs c with
    | some true => .int a
    | some false => .int b
    | none => .ite c (.int a) (.int b)
  | t => t

variable {a h c : Term} {hs : List Term} {b : Bool} [Meaning]
  {p : Schema.Program} {ρ : Valuation}

theorem built (ok : fromNode a b h = true) (fact : h.holds p ρ) :
    a.val p ρ = Image.bool b := by
  unfold fromNode at ok
  split at ok <;> try contradiction
  rename_i x y _ l _
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true ok
  rw [Term.holdsEq] at fact
  rw [Term.valIsSome,fact,Term.valNode]
  cases l <;> rfl

theorem inferred (ok : (hs.any (support a b)) = true)
    (facts : ∀ t ∈ hs, t.holds p ρ) : a.val p ρ = Image.bool b := by
  obtain ⟨h,mem,hit⟩ := List.any_eq_true.mp ok
  have htrue := facts h mem
  rcases Bool.or_eq_true_iff.mp hit with eq|node
  · rw [of_decide_eq_true eq,Term.holdsEq] at htrue
    cases b <;> exact htrue
  · exact built node htrue

theorem chosen (ok : choice hs c = some b) (facts : ∀ t ∈ hs, t.holds p ρ) :
    c.holds p ρ ↔ b = true := by
  unfold choice at ok
  split at ok <;> try contradiction
  rename_i a flag
  split at ok
  · rename_i pos
    cases ok
    rw [Term.holdsEq,inferred pos facts]
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  split at ok <;> try contradiction
  rename_i neg
  cases ok
  rw [Term.holdsEq,inferred neg facts]
  cases flag <;> simp [Image.bool]

theorem preserves (facts : ∀ t ∈ hs, t.holds p ρ) (x : Term) :
    (reduce hs x).sem p ρ = x.sem p ρ := by
  fun_induction reduce hs x
  case case1 left right => simp only [Term.sem,left,right]
  case case2 yes =>
    have h := (chosen yes facts).mpr rfl
    unfold Term.holds at h
    rw [Term.sem,Term.sem,if_pos h]
    rfl
  case case3 no =>
    have h := mt (chosen no facts).mp Bool.false_ne_true
    unfold Term.holds at h
    rw [Term.sem,Term.sem,if_neg h]
    rfl
  all_goals rfl

#print axioms built
#print axioms inferred
#print axioms chosen
#print axioms preserves
end Makoto.S1.Raw.Full.Calls.Series.Control
