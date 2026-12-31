import HostProjectedAppliedBind

/-! The generated list owes a claim for every requires clause.
    Fulfil those claims in the original arguments' exact environment.
    No assumption about the meaning of any declaration is needed. -/
namespace Makoto.S1.HostReserve.Projected.Applied
open Schema Raw Full
open Goal.WindowsMeaning
open Goal.WindowsMeaning.Specifications
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {ρ : Goal.Valuation} {u : Goal.View}
    {E : Goal.Env} {S T : Goal.Scope} {ds : List Goal.Duty} {xs : List Spec} {i : Nat}
    {g : SpecFn} {term : Goal.Term} {ts : List Goal.Term} {b : SpecBinOp}
    {e x y : Spec} {ty : Schema.Ty} {sp : Schema.Span} {m : Goal.Meaning}

variable [Goal.Meaning]

theorem claims {cs : List Clause} (shown : Goal.Shows p ρ E u)
    (made : cs.mapM (fun c => Goal.render p E true c.prop) = some ts)
    (ready : Duty.Ready p ρ S) (sat : Duty.Satisfied p ρ (ts.flatMap S.owe)) :
    ∀ c ∈ cs, (Goal.mean p u c.prop).yes := by
  induction cs generalizing ts with
  | nil => simp
  | cons c cs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at made
    obtain ⟨a,first,bs,rest,rfl⟩ := made
    rw [List.flatMap_cons] at sat
    obtain ⟨one,more⟩ := Duty.splitDuties sat
    rw [List.forall_mem_cons]
    exact ⟨(Duty.present shown first).mp (Duty.owed ready one),ih rest more⟩

theorem arguments (shown : Goal.Shows p ρ E u)
    (use : xs.all Ensure.enabled = true)
    (made : Goal.dutiesAll p E S xs = some (ds,T))
    (ready : Duty.Ready p ρ S) (sat : Duty.Satisfied p ρ ds) :
    T = S ∧ ∀ x ∈ xs, Ensure.Safe p u x := by
  induction xs generalizing ds T with
  | nil => cases made; exact ⟨rfl,by simp⟩
  | cons x xs ih =>
    simp only [Goal.dutiesAll,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at made
    obtain ⟨_,_,first,_,_,rest,rfl,rfl⟩ := made
    simp only [List.all_cons,Bool.and_eq_true] at use
    obtain ⟨rfl,safe⟩ := Ensure.interpret shown use.1 first
    obtain ⟨one,more⟩ := Duty.splitDuties sat
    obtain ⟨rfl,h⟩ := ih use.2 rest more
    rw [List.forall_mem_cons]
    exact ⟨rfl,safe one ready,h⟩

#print axioms claims
#print axioms arguments
end Makoto.S1.HostReserve.Projected.Applied
