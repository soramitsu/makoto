import StatsConstructorLogic

/-! Recover the checked declaration, actual body and clauses from generation.
    The two result clauses are evaluated on a stored value, independently
    of the generated terms. -/
namespace Makoto.S1.Raw.Full.StatsConstructor
open Schema Goal StatsRefinement
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 2048

variable {p : Program} {c : Plan} {l : Layout} {i j : Nat} {f : Func}
variable {a b r s x y : Int} {v : Value} {e : Spec} {cs : List Clause}

theorem literal_ok {t : IntTy} {str : String} (h : literal t str = some x) :
    str.toInt? = some x ∧ Data.inRange t x = true ∧
    constant (.Int str t) = some (number x t) := by
  simp only [literal,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,read,_,valid,rfl⟩ := h
  simp [guard] at valid
  exact ⟨read,valid,by simp [constant,read,valid,guard]⟩

private theorem lift_ok (h : resultField l i j e = true) (atField : fieldAt v j = some x) :
    liftedResult v e = some x := by
  unfold resultField at h
  split at h <;> try contradiction
  simp only [decide_eq_true_eq] at h
  obtain ⟨_,_,rfl,_⟩ := h
  exact atField

private theorem pred_ok (h : resultOrder l i e = true) (sp : Span) :
    satisfied (StatsRefinement.value l r s) ⟨e,.Refinement,sp⟩ = some (decide (s ≤ r)) := by
  unfold resultOrder at h
  split at h <;> try contradiction
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
  have a := lift_ok (v := StatsRefinement.value l r s) (x := s) left rfl
  have b := lift_ok (v := StatsRefinement.value l r s) (x := r) right rfl
  simp [satisfied,a,b]

private theorem equation_ok (h : equation l i j e = some x) (atField : fieldAt v j = some y) :
    fieldEq v e = some (y == x) := by
  unfold equation at h
  split at h <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,valid,num⟩ := h
  simp [guard] at valid
  obtain ⟨_,rfl,_⟩ := valid
  simp [fieldEq,atField,(literal_ok num).1]

theorem contract_iff (h : contract l i cs = some (x,y)) :
    (∀ clause ∈ cs, satisfied (StatsRefinement.value l r s) clause = some true) ↔
    s ≤ r ∧ r = x ∧ s = y := by
  unfold contract at h
  split at h <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,_,_,pred,_,first,_,second,rfl,rfl⟩ := h
  simp [guard] at pred
  have a := equation_ok (v := StatsRefinement.value l r s) (y := r) first rfl
  have b := equation_ok (v := StatsRefinement.value l r s) (y := s) second rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,pred_ok pred]
  simp [satisfied,a,b]

def Body (f : Func) (c : Plan) : Prop :=
  ∃ r s k ka kb kc,
    constant (.Int r c.layout.word) = some (number c.first c.layout.word) ∧
    constant (.Int s c.layout.word) = some (number c.second c.layout.word) ∧
    f.body = some [⟨.Let 0 (.Struct c.layout.base [.Const (.Int r c.layout.word),.Const (.Int s c.layout.word)]),k,ka⟩,
      ⟨.Let 1 (.Coerce (.Move 0)),c.introSite,kb⟩,⟨.Return (some (.Move 1)),c.returnSite,kc⟩]

structure Checked (p : Program) (f : Func) (c : Plan) : Prop where
  recognized : recognize p c.refined = some c.layout
  static : Static.function p f = true
  params : f.params = []
  ret : f.ret = .Refined c.refined
  slots : locals c.layout c.refined f.locals = true
  clauses : contract c.layout c.refined f.ensures = some (c.expectedFirst,c.expectedSecond)
  body : Body f c
  left : Data.inRange c.layout.word c.first = true
  right : Data.inRange c.layout.word c.second = true

theorem checked (h : plan p f = some c) : Checked p f c := by
  unfold plan at h
  split at h <;> try contradiction
  rename_i n rt
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at h
  obtain ⟨lay,ok,_,empty,_,slots,x,y,ens,code,body,h⟩ := h
  simp [guard] at empty slots
  unfold readBody at h
  split at h <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,valid,_,one,_,two,rfl⟩ := h
  simp [guard] at valid
  obtain ⟨rfl,rfl,rfl,_⟩ := valid
  have ra := literal_ok one
  have sb := literal_ok two
  exact ⟨ok,slots.2,by simp_all only,rt,slots.1,ens,
    ⟨_,_,_,_,_,_,ra.2.2,sb.2.2,body⟩,ra.2.1,sb.2.1⟩

theorem checked_iff [Meaning] (h : plan p f = some c) :
    AllValid p c.questions ↔
      Valid p c.refined c.result ∧ ∀ clause ∈ f.ensures, satisfied c.result clause = some true := by
  have h' := checked h
  rw [validity_iff h'.recognized h'.left h'.right,Plan.result,contract_iff h'.clauses,pair_iff h'.recognized]
  simp [Plan.correct,h'.left,h'.right]

end Makoto.S1.Raw.Full.StatsConstructor
