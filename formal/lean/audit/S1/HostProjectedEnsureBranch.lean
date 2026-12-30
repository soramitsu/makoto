import HostProjectedEnsureSafety

/-! Translate the path conditions of both Boolean operators and
    conditional expressions, then discharge a selected read using its
    exact bound and the original sequence values. -/
namespace Makoto.S1.HostReserve.Projected.Ensure
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {E : Goal.Env} {ρ : Goal.Valuation} {u : Goal.View}
    {e x y : Spec} {ty : Schema.Ty} {sp : Schema.Span} {b : SpecBinOp}
    {op : MachineOp} {word : IntTy}

variable [Goal.Meaning]

theorem binary (shown : Goal.Shows p ρ E u) {b : SpecBinOp} {ty : Schema.Ty}
    (legal : b ≠ .Div ∧ b ≠ .Mod)
    (left : Read p E ρ u x) (right : Read p E ρ u y) :
    Read p E ρ u ⟨.Binary b x y,ty,sp⟩ := by
  intro S T ds hit
  rw [Goal.duties] at hit
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at hit
  obtain ⟨_,_,first,hit⟩ := hit
  obtain ⟨rfl,yes⟩ := left first
  split at hit
  case h_1 | h_2 =>
    simp only [Prod.exists,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨_,tr,_,_,second,rfl,rfl⟩ := hit
    refine ⟨rfl,fun ok ready => ?_⟩
    obtain ⟨lo,hi⟩ := Duty.splitDuties ok
    rw [Safe]
    refine ⟨yes lo ready,fun condition => (right second).2 hi
      (Duty.assume ready ((Duty.present shown tr).mpr ?_))⟩
    exact condition
  · simp only [Prod.exists,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨_,tr,_,_,second,rfl,rfl⟩ := hit
    refine ⟨rfl,fun ok ready => ?_⟩
    obtain ⟨lo,hi⟩ := Duty.splitDuties ok
    rw [Safe]
    exact ⟨yes lo ready,fun condition => (right second).2 hi
      (Duty.assume ready (Goal.Term.holdsNot.mpr fun t => condition ((Duty.present shown tr).mp t)))⟩
  · exact (legal.1 rfl).elim
  · exact (legal.2 rfl).elim
  simp only [Prod.exists,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
  obtain ⟨_,_,second,rfl,rfl⟩ := hit
  obtain ⟨rfl,yes'⟩ := right second
  refine ⟨rfl,fun ok ready => ?_⟩
  rw [Safe]
  exact ⟨yes (Duty.splitDuties ok).1 ready,fun _ => yes' (Duty.splitDuties ok).2 ready⟩

theorem selected (shown : Goal.Shows p ρ E u) {ty : Schema.Ty}
    (test : Read p E ρ u e) (a : Read p E ρ u x)
    (b : Read p E ρ u y) :
    Read p E ρ u ⟨.If e x y,ty,sp⟩ := by
  intro S T ds ok
  simp only [Goal.duties,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,one,_,cond,_,_,left,_,_,right,rfl,rfl⟩ := ok
  obtain ⟨rfl,safe⟩ := test one
  refine ⟨rfl,fun ok base => ?_⟩
  obtain ⟨both,last⟩ := Duty.splitDuties ok
  obtain ⟨first,more⟩ := Duty.splitDuties both
  rw [Safe]
  exact ⟨safe first base,fun yes => (a left).2 more (Duty.assume base ((Duty.present shown cond).mpr yes)),
    fun no => (b right).2 last
      (Duty.assume base (Goal.Term.holdsNot.mpr fun x => no ((Duty.present shown cond).mp x)))⟩

theorem index (shown : Goal.Shows p ρ E u) {ty : Schema.Ty}
    (a : Read p E ρ u x) (b : Read p E ρ u y) :
    Read p E ρ u ⟨.SeqIndex x y,ty,sp⟩ := by
  intro S T ds ok
  simp only [Goal.duties,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,first,_,_,second,seq,source,ix,key,rfl,rfl⟩ := ok
  obtain ⟨rfl,left⟩ := a first
  obtain ⟨rfl,right⟩ := b second
  refine ⟨rfl,fun ok base => ?_⟩
  obtain ⟨both,last⟩ := Duty.splitDuties ok
  obtain ⟨one,two⟩ := Duty.splitDuties both
  rw [Safe]
  refine ⟨left one base,right two base,?_⟩
  have hx : ix.val p ρ = Goal.mean p u y := Goal.renders y shown key
  have hs : seq.val p ρ = Goal.mean p u x := Goal.renders x shown source
  simpa only [Goal.Term.inside,Goal.Term.and,Goal.Term.le,Goal.Term.lt,Goal.Term.holdsAnd,
    Goal.Term.holdsLe,Goal.Term.holdsLt,Goal.Term.valLen,Goal.Term.valInt,Goal.Image.numInt,
    hx,hs] using Duty.owed base last


#print axioms binary
#print axioms selected
#print axioms index
end Makoto.S1.HostReserve.Projected.Ensure
