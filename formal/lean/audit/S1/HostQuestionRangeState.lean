import HostQuestionRange
import DataGoalFlow

/-! Extending the valuation by a checked endpoint. Its new variable
    refers to the exact number assigned by the running machine. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {p : Schema.Program} {f : Func} {s t : Store} {σ τ : Sym} {l n : Nat}
  {vers vers' : List Nat} {j : Int} {v : Term}

theorem lowNext (old : v.low n = true) : v.low (n+1) = true := by
  induction v with
  | var x => cases x <;> simp [Term.low] at old ⊢; omega
  | int | prop | nil => rfl
  | all _ _ a ih | any _ _ a ih | node _ _ a ih | not a ih | neg a ih | bnot a ih
  | test _ a ih | pow a ih | len a ih | fill _ a ih | field _ _ a ih | isSome a ih
  | tag _ a ih | payload _ _ _ a ih | app _ a ih =>
    simp only [Term.low] at old ⊢; exact ih old
  | cons a b ia ib | bin _ a b ia ib | word _ _ _ a b ia ib | get _ a b ia ib | update _ _ a b ia ib =>
    simp only [Term.low,Bool.and_eq_true] at old ⊢
    exact ⟨ia old.1,ib old.2⟩
  | ite a b c ia ib ic | set _ a b c ia ib ic | part a b c ia ib ic | loan a b c ia ib ic
  | pick _ _ _ a b c ia ib ic =>
    simp only [Term.low,Bool.and_eq_true] at old ⊢
    exact ⟨⟨ia old.1.1,ib old.1.2⟩,ic old.2⟩
  | splice a b c d ia ib ic id =>
    simp only [Term.low,Bool.and_eq_true] at old ⊢
    exact ⟨⟨⟨ia old.1.1.1,ib old.1.1.2⟩,ic old.1.2⟩,id old.2⟩

def endpoint (n : Nat) : Term := .var (.free n (.Int .Usize))

theorem declaredIndex (ok : indexLocal f l = true) :
    ∃ d, f.locals[l]? = some d ∧ d.ty = .Int .Usize := by
  simp only [indexLocal,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨d,at',_,ty⟩ := ok
  exact ⟨d,at',ty⟩

theorem indexShape (idx : indexLocal f l = true) (before : typed p f s = true)
    (range : Data.inRange .Usize j = true) (put : s.replace l (number j .Usize) = some t) :
    typed p f t = true := by
  obtain ⟨d,decl,ty⟩ := declaredIndex idx
  have len : t.locals.length = s.locals.length := by
    simp only [Store.replace,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at put
    obtain ⟨_,_,rfl⟩ := put
    simp
  simp only [typed,Bool.and_eq_true,beq_iff_eq,Static.zipAll] at before ⊢
  refine ⟨len.trans before.1,?_⟩
  intro k x c slot at'
  by_cases eq : k = l
  · subst k
    rw [Static.slotEq put] at slot
    rw [decl] at at'
    cases at'
    cases slot
    simp [ty,number,fits,range]
  · rw [Static.slotNe put eq] at slot
    exact before.2 k x c slot at'

theorem indexState {more : Term → List Term} (idx : indexLocal f l = true)
    (ok : define p f n vers σ l v more = some (τ,vers')) (old : σ.low n = true) :
    τ.low (n+1) = true ∧ τ.cur = σ.cur.set l (some (endpoint n)) ∧
    τ.at l = some (endpoint n) ∧
    τ.facts = σ.facts ++ [(endpoint n).eq v,(endpoint n).range .Usize] ++ more (endpoint n) := by
  obtain ⟨d,decl,ty⟩ := declaredIndex idx
  have wfU : wf p (.Int .Usize) (endpoint n) = some [(endpoint n).range .Usize] := rfl
  simp only [define,version,decl,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
  obtain ⟨_,small,_,_,⟨_,rfl,k,_,ws,known,rfl,rfl⟩,x,at',_,extra,rfl,_⟩ := ok
  rw [ty] at known at' ⊢
  change wf p (.Int .Usize) (endpoint n) = some ws at known
  rw [wfU] at known
  cases known
  have eq : x = endpoint n := by
    simp only [Sym.at,List.getElem?_set,if_true] at at'
    split at at' <;> simp only [Option.join_some,Option.join_none,Option.some.injEq,reduceCtorEq] at at'
    exact at'.symm
  subst x
  refine ⟨?_,rfl,at',by simp [endpoint]⟩
  simp only [Sym.low,Bool.and_eq_true,List.all_append,List.all_cons,List.all_nil] at old ⊢
  have low := lowNext small
  refine ⟨⟨⟨⟨List.all_eq_true.mpr fun t inside => lowNext (List.all_eq_true.mp old.1 t inside),?_⟩,
    ?_⟩,extra⟩,?_⟩
  · simp [Term.low,low]
  · simp [Term.range,Term.and,Term.le,Term.low,endpoint]
  · refine List.all_eq_true.mpr fun t ht => ?_
    rcases List.mem_or_eq_of_mem_set ht with h | rfl
    · have bound := List.all_eq_true.mp old.2 t h
      cases t with
      | none => rfl
      | some u => exact lowNext (v := u) bound
    · simp [Term.low]

variable [Meaning] {ρ : Valuation} {ℓ : Nat → Nat}

theorem indexDefined {more : Term → List Term} (idx : indexLocal f l = true)
    (ok : define p f n vers σ l v more = some (τ,vers')) (old : σ.low n = true)
    (h : Holds p f ℓ ρ σ s) (val : v.val p ρ = .int j)
    (range : Data.inRange .Usize j = true) (put : s.replace l (number j .Usize) = some t)
    (extra : ∀ ρ', Agree n ρ ρ' → (endpoint n).val p ρ' = .int j →
      ∀ g ∈ more (endpoint n), g.holds p ρ') :
    ∃ ρ', Agree n ρ ρ' ∧ Holds p f ℓ ρ' τ t := by
  obtain ⟨d,decl,ty⟩ := declaredIndex idx
  refine defines ok old h.fine h.facts h.sim decl ?_ ?_ put (indexShape idx h.shape range put)
    h.long (fun u eq => by rw [ty] at eq; cases eq) ?_
  · rw [ty,val]
    exact .int fun _ => range
  · rw [val]
    exact scalar rfl
  · intro ρ' same fresh
    rw [ty,val] at fresh
    rw [ty]
    exact extra ρ' same fresh

#print axioms indexState
#print axioms indexDefined
end Makoto.S1.Raw.Full.HostQuestions
