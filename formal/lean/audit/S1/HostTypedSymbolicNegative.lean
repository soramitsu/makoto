import HostTypedSymbolicExecution

/-! Changing the executed return retains the arithmetic safety goal,
    ranking and original equations, but falsifies the postcondition
    for the admissible pair (0,1). An empty parameter list cannot
    make induction succeed by an impossible domain assumption. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Addition
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

def wrong := exampleProgram false true "1"

theorem generatedWrong : generate wrong = some (rows 0) := by cbv

theorem falsePost : (∃ M, Follows wrong M) ∧ ¬ Generated.AllGoals wrong (rows 0) := by
  have order : Groups.check wrong ranks = true := by cbv
  letI : Meaning := Groups.model wrong ranks
  have eqs := (Groups.interpreted order).1
  refine ⟨⟨_,eqs⟩,?_⟩
  intro all
  let ρ : Valuation := fun x => if x = (version 0).name then .int 0 else .int 1
  have law := all _ eqs (.obligation (post 0))
    (show Ukehi.Claim.obligation (post 0) ∈ [.obligation safety,.obligation (post 0)]
      from List.mem_cons_of_mem _ List.mem_cons_self)
  have good : ∀ v ∈ (post 0).binders, Fit wrong false v.ty (ρ v.name) := by
    intro v inside
    simp only [post,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl|rfl|rfl <;> apply Fit.int <;> intro bad <;> contradiction
  have z : (ref 0).val wrong ρ = .int 0 := rfl
  have one : (ref 1).val wrong ρ = .int 1 := rfl
  have reached : (ref 2).val wrong ρ = .int 1 := rfl
  have yes : ∀ t ∈ (post 0).hyps, t.holds wrong ρ := by
    intro t ht
    change t ∈ [(ref 0).range .U64,(ref 1).range .U64,.bin .le total (.int (Goal.high .U64)),
      .bin .eq (ref 2) total,(ref 2).range .U64] at ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · rw [Term.range,Term.holdsAnd,Term.holdsLe,Term.holdsLe,z]
      change (0 : Int) ≤ 0 ∧ 0 ≤ Goal.high .U64
      decide
    · rw [Term.range,Term.holdsAnd,Term.holdsLe,Term.holdsLe,one]
      change (0 : Int) ≤ 1 ∧ 1 ≤ Goal.high .U64
      decide
    · rw [Term.holdsLe,total,Term.valBin,z,one]
      change 1 ≤ Goal.high .U64
      decide
    · rw [Term.holdsEq,total,Term.valBin,z,one,reached]; rfl
    · rw [Term.range,Term.holdsAnd,Term.holdsLe,Term.holdsLe,reached]
      change (0 : Int) ≤ 1 ∧ 1 ≤ Goal.high .U64
      decide
  have hit := law ρ good yes
  have predicted : Meaning.value 0 [.int 0,.int 1] = .int 1 := by
    have run : Driver.invoke wrong (Driver.eval wrong 12) 0 [0,1] = some 1 := by cbv
    exact Driver.invoked eqs (Driver.faithful eqs 12) run
  change (Term.bin .eq (ref 0) (.app 0 (.cons (ref 0) (.cons (ref 1) .nil)))).holds wrong ρ at hit
  rw [Term.holdsEq,z,Term.valApp,Term.valCons,Term.valCons,Term.valNil,
    z,one,Image.childrenNode,Image.childrenNode,Image.childrenNode,predicted] at hit
  exact (by decide : (0 : Int) ≠ 1) (congrArg Image.num hit)

theorem rejected {bs : List UInt8} (bad : decodeAll bs = some wrong)
    (u : Groups.Scheme) (h : Table) (d n : Nat) :
    Generated.Groups.Induction.verify bs u h d n = none := by
  cases pass : Generated.Groups.Induction.verify bs u h d n with
  | none => rfl
  | some pair =>
    obtain ⟨p,t⟩ := pair
    have readBack := (Generated.Groups.accepted.mp (Generated.Groups.inspected.mp
      (Generated.Groups.Induction.verified.mp pass).1).1).1
    rw [bad] at readBack
    obtain rfl := Option.some.inj readBack
    have gen := (Generated.Groups.Induction.source pass).2.1
    rw [generatedWrong] at gen
    obtain rfl := Option.some.inj gen
    exact False.elim (falsePost.2 (Generated.Groups.Induction.discharged pass))

theorem emptyDomain {p : Schema.Program} {g : SpecFn} {i : Nat} (idx : p.specFns[i]? = some g)
    (empty : g.params = []) (h : Table) (n : Nat) : Symbolic.review p h n = false := by
  cases pass : Symbolic.review p h n with
  | false => rfl
  | true =>
    have same := of_decide_eq_true (Bool.and_eq_true_iff.mp pass).1
    have bound : i < h.length := by rw [same]; exact (List.getElem?_eq_some_iff.mp idx).choose
    exact False.elim ((Symbolic.reviewed pass idx (List.getElem?_eq_getElem bound)).1 empty)

#print axioms generatedWrong
#print axioms falsePost
#print axioms rejected
#print axioms emptyDomain
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Addition
