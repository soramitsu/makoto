import CoreVCGoals

/-! Relate concrete expression results to raw terms, including absent
slots, signed bounds and the distinction between propositions and Bool. -/
namespace Makoto.S1.CoreVC
open Bridge Bridge.Emit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {f : Schema.Func} {s : State} {p : Path} {ρ : Env}
  {k : Scalar} {e : Expr} {v : Term} {x : Int} {i : Nat}

theorem fits_bound {ty : Schema.IntTy} :
    (bound ty v).holds ρ ↔ (Scalar.num ty).fits (v.val ρ) := by
  simp [Term.holds,bound,Term.val,Scalar.fits]

theorem carried (frame : Frame f s) : Carried (layout f) s := by
  intro i x atI flag
  obtain ⟨k,h,ok⟩ := frame i x atI
  obtain ⟨d,seen,eq⟩ := Option.bind_eq_some_iff.mp h
  simp only [kind,layout,List.getElem?_map,seen,Option.map_some,eq,Option.some.injEq,
    beq_iff_eq,Option.some.injEq] at flag
  cases flag
  exact ok

theorem frame_set (frame : Frame f s) (dest : slot f i = some k)
    (range : k.fits x) : Frame f (Bridge.set s i x) := by
  intro j y atJ
  by_cases h : j = i
  · subst j
    simp [Bridge.set] at atJ
    exact ⟨k,dest,atJ ▸ range⟩
  · exact frame j y (by simpa [Bridge.set,h] using atJ)

theorem plain_fit {arg : Option Int} (frame : Frame f s) (ok : plain f k e = true)
    (read : eval s arg e = some x) : k.fits x := by
  cases e <;> simp only [plain,beq_iff_eq,decide_eq_true_eq,Bool.false_eq_true] at ok
  case localVar i =>
    obtain ⟨a,src,fit⟩ := frame i x read
    cases Option.some.inj (src.symm.trans ok)
    exact fit
  case lit =>
    cases read
    exact ok
  case flag b =>
    cases ok
    cases read
    cases b <;> decide
  case decide a =>
    cases ok
    simp only [eval,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at read
    obtain ⟨y,_,rfl⟩ := read
    split <;> decide

private theorem op_eval (op : Bin) (a b : Term) :
    (opTerm op a b).val ρ = compute op (a.val ρ) (b.val ρ) := by cases op <;> rfl

theorem translated {r : Option Term} (scope : Scoped p)
    (res : ∀ t, r = some t → Within p.decls.length t)
    (done : emitExpr p r e = some v) :
    Within p.decls.length v ∧
    ∀ {s : State} {ρ : Env} {out : Option Int}, Realizes p s ρ →
      (∀ t, r = some t → out = some (t.val ρ)) → eval s out e = some (v.val ρ) := by
  induction e generalizing v with
  | localVar i => exact ⟨scope.2 i v done,fun real _ => real.2.2 i v done⟩
  | result => exact ⟨res v done,fun _ val => val v done⟩
  | lit | flag => cases done; exact ⟨trivial,fun _ _ => rfl⟩
  | bin op l h left right =>
    simp only [emitExpr,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at done
    obtain ⟨a,xa,b,xb,rfl⟩ := done
    obtain ⟨sa,va⟩ := left xa
    obtain ⟨sb,vb⟩ := right xb
    refine ⟨by cases op <;> exact ⟨sa,sb⟩,?_⟩
    intro s ρ out real val
    simp only [eval,va real val,vb real val,op_eval]
    rfl
  | conj l h left right =>
    simp only [emitExpr,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at done
    obtain ⟨a,xa,b,xb,rfl⟩ := done
    obtain ⟨sa,va⟩ := left xa
    obtain ⟨sb,vb⟩ := right xb
    refine ⟨⟨sa,sb⟩,?_⟩
    intro s ρ out real val
    simp only [eval,va real val,vb real val]
    rfl
  | neg a ih | decide a ih =>
    simp only [emitExpr,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at done
    obtain ⟨b,xb,rfl⟩ := done
    obtain ⟨sb,vb⟩ := ih xb
    refine ⟨sb,?_⟩
    intro s ρ out real val
    simp only [eval,vb real val]
    rfl

theorem source (scope : Scoped p) (done : emitExpr p none e = some v) :
    Within p.decls.length v ∧
    ∀ {s : State} {ρ : Env}, Realizes p s ρ → eval s none e = some (v.val ρ) := by
  obtain ⟨sv,val⟩ := translated (r := none) scope (fun _ h => nomatch h) done
  exact ⟨sv,fun real => val real (fun _ h => nomatch h)⟩

theorem valid_parts {xs ys : List Goal} (h : Valid (xs ++ ys)) : Valid xs ∧ Valid ys :=
  ⟨fun g m => h g (List.mem_append_left _ m),fun g m => h g (List.mem_append_right _ m)⟩

theorem discharge {site n : Nat} {label : String}
    (valid : (goal f site p label v n).valid) (real : Realizes p s ρ) :
    v.holds ρ := valid ρ real.1 real.2.1

theorem extend {c : Cursor} {qs : List Term} (sc : Scoped c.path)
    (ok : ∀ t ∈ qs, Within c.path.decls.length t) :
    Scoped (c.learn qs).path := by
  refine ⟨?_,sc.2⟩
  intro t m
  exact (List.mem_append.mp m).elim (sc.1 t) (ok t)

theorem learn {c : Cursor} {qs : List Term} (real : Realizes c.path s ρ)
    (ok : Holds qs ρ) : Realizes (c.learn qs).path s ρ := by
  refine ⟨real.1,?_,real.2.2⟩
  intro t m
  exact (List.mem_append.mp m).elim (real.2.1 t) (ok t)

end Makoto.S1.CoreVC
