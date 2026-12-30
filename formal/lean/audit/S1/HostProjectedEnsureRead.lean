import HostProjectedEnsureBranch

/-! Check the entire expression in its return environment. An old
    subtree can change the meaning of every local, including nested
    selectors and branch conditions. -/
namespace Makoto.S1.HostReserve.Projected.Ensure
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {E : Goal.Env} {ρ : Goal.Valuation} {u : Goal.View}
    {e x y : Spec} {ty : Schema.Ty} {sp : Schema.Span} {b : SpecBinOp}
    {op : MachineOp} {word : IntTy}
variable [Goal.Meaning]

theorem machine (legal : op ≠ .Shl ∧ op ≠ .ShlWrap ∧ op ≠ .Shr)
    (one : Read p E ρ u x) (two : Read p E ρ u y) :
    Read p E ρ u ⟨.Machine op word [x,y],ty,sp⟩ := by
  intro S T ds ok
  simp only [Goal.duties,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    legal.1,legal.2.1,legal.2.2,false_or,if_false,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at ok
  obtain ⟨_,_,left,_,_,right,rfl,rfl⟩ := ok
  obtain ⟨rfl,a⟩ := one left
  obtain ⟨rfl,b⟩ := two right
  refine ⟨rfl,fun sat ready => ?_⟩
  obtain ⟨first,last⟩ := Duty.splitDuties sat
  rw [Safe]
  exact ⟨a first ready,b last ready⟩

theorem interpret (shown : Goal.Shows p ρ E u) (ok : enabled e = true) :
    Read p E ρ u e := by
  induction e using enabled.induct generalizing E u <;>
    simp only [enabled,Bool.and_eq_true,decide_eq_true_eq] at ok <;> try contradiction
  all_goals first
    | (intro S T ds done; cases done; exact ⟨rfl,fun _ _ => by rw [Safe]; first | exact True.intro | exact ok⟩)
    | (rename_i ih; exact ih shown ok)
    | (rename_i ih; exact ih (E := {E with cur := E.old}) (u := {u with cur := u.old})
        ⟨shown.old,shown.old,shown.result,shown.bound⟩ ok)
    | (rename_i left right; exact binary shown ok.1.1 (left shown ok.1.2) (right shown ok.2))
    | (rename_i test a b; exact selected shown (test shown ok.1.1) (a shown ok.1.2) (b shown ok.2))
    | (rename_i a b; exact index shown (a shown ok.1) (b shown ok.2))
    | (rename_i ih; exact unary shown (ih shown ok.2))
    | (rename_i a b; exact machine ok.1.1 (a shown ok.1.2) (b shown ok.2))

#print axioms machine
#print axioms interpret
end Makoto.S1.HostReserve.Projected.Ensure
