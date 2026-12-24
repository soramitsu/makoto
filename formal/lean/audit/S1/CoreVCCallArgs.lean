import CoreVCCalls

/-! Substitution of actual operands at the caller's live valuation.
The argument frame is reconstructed from scratch in formal-parameter order. -/
namespace Makoto.S1.CoreVC.Calls
open Bridge Bridge.Emit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {f g : Schema.Func} {s t : State} {p : Cursor} {ρ : Env}
  {es : List Expr} {xs : List Term} {args : List Schema.Arg}
  {site n : Nat} {e : Expr} {term : Term}

private theorem decoded {x : Schema.Operand} {k : Scalar} (h : expect f x k = some e) :
    operand f x = some (k,e) := by
  rw [expect] at h
  obtain ⟨⟨a,b⟩,read,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨eq,out⟩ := guard_ok h
  have same : a = k := beq_iff_eq.mp eq
  have eqE : b = e := Option.some.inj out
  exact same ▸ eqE ▸ read

theorem substituted_scope (sc : Scoped p.path) (code : es.mapM (emitExpr p.path none) = some xs)
    {i : Nat} (atI : xs[i]? = some term) : Within p.path.decls.length term := by
  induction es generalizing i xs with
  | nil => cases code; simp at atI
  | cons a es ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at code
    obtain ⟨v,h,vs,more,rfl⟩ := code
    cases i with
    | zero => cases atI; exact (source sc h).1
    | succ i => exact ih more (i := i) atI

theorem arguments {start : Nat}
    (ok : actuals f g start args = some es)
    (code : es.mapM (emitExpr p.path none) = some xs)
    (sc : Scoped p.path) (frame : Frame f s) (live : Realizes p.path s ρ) :
    ∃ vs, readArgs f s args = some vs ∧ vs.length = args.length ∧
      (∀ i x, vs[i]? = some x → ∃ k, slot g (start+i) = some k ∧ k.fits x) ∧
      ∀ (i : Nat) (u : Term), xs[i]? = some u → vs[i]? = some (u.val ρ) := by
  induction args generalizing es xs start with
  | nil =>
    cases ok
    cases code
    exact ⟨[],rfl,rfl,by simp,by simp⟩
  | cons a rest ih =>
    cases a <;> try contradiction
    case Value op =>
      rw [actuals] at ok
      obtain ⟨k,ty,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨e,read,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨allowed,ok⟩ := guard_ok ok
      obtain ⟨es,tail,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at code
      obtain ⟨v,h,ts,more,rfl⟩ := code
      obtain ⟨vs,done,len,fit,eq⟩ := ih tail more
      have value := (source sc h).2 live
      refine ⟨v.val ρ :: vs,?_,by simp [len],?_,?_⟩
      · simp [readArgs,decoded read,value,done]
      · intro i x seen
        cases i with
        | zero => cases seen; exact ⟨k,ty,plain_fit frame allowed value⟩
        | succ i =>
          rw [show start+(i+1) = start+1+i by omega]
          exact fit i x seen
      · intro i u seen
        cases i with
        | zero => cases seen; rfl
        | succ i => exact eq i _ seen

theorem admitted_args (ok : actuals f g 0 args = some es)
    (code : es.mapM (emitExpr p.path none) = some xs)
    (sc : Scoped p.path) (frame : Frame f s) (live : Realizes p.path s ρ) :
    ∃ vs, readArgs f s args = some vs ∧ vs.length = args.length ∧
      Frame g (initial vs) ∧ Realizes (substPath p.path.decls xs) (initial vs) ρ := by
  obtain ⟨vs,done,len,fit,eq⟩ := arguments ok code sc frame live
  refine ⟨vs,done,len,?_,live.1,by simp [substPath,Holds],eq⟩
  simpa [Frame,initial] using fit

theorem subst_scope (sc : Scoped p.path) (code : es.mapM (emitExpr p.path none) = some xs)
    {ds : List (String × Carrier)} (long : p.path.decls.length ≤ ds.length) :
    Scoped (substPath ds xs) := by
  refine ⟨by simp [substPath],?_⟩
  intro i t found
  exact (substituted_scope sc code (i := i) found).mono long

theorem contract {ds : List (String × Carrier)} {out : Option Int} {r : Option Term}
    {facts : List Term} (sc : Scoped (substPath ds xs))
    (res : ∀ v, r = some v → Within ds.length v)
    (code : es.mapM (emitExpr (substPath ds xs) r) = some facts) :
    (∀ t ∈ facts, Within ds.length t) ∧
    ∀ {s : State} {ρ : Env}, Realizes (substPath ds xs) s ρ →
      (∀ v, r = some v → out = some (v.val ρ)) →
      (TrueAt s out es ↔ Holds facts ρ) := by
  induction es generalizing facts with
  | nil =>
    cases code
    simp [TrueAt,Holds]
  | cons a es ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at code
    obtain ⟨v,h,vs,more,rfl⟩ := code
    obtain ⟨scope,val⟩ := translated sc res h
    obtain ⟨tail,ok⟩ := ih more
    refine ⟨by simpa only [List.forall_mem_cons] using And.intro scope tail,?_⟩
    intro s ρ live result
    simp only [TrueAt,Holds,List.forall_mem_cons,val live result,Option.some.injEq]
    exact and_congr Iff.rfl (ok live result)

theorem requires_hold {facts : List Term}
    (valid : Valid (obligations f p site n facts)) (live : Realizes p.path s ρ) :
    Holds facts ρ := by
  induction facts generalizing n with
  | nil => simp [Holds]
  | cons q qs ih =>
    rw [obligations] at valid
    intro v mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact discharge (valid _ List.mem_cons_self) live
    · exact ih (fun g h => valid g (List.mem_cons_of_mem _ h)) v later

end Makoto.S1.CoreVC.Calls
