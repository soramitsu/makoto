import CoreVCRec

/-! Evaluate the source tuple twice, before and after substitution of the
actual arguments. Parameter preservation identifies the first evaluation
with the caller's entry measure, including after an arbitrary join. -/
namespace Makoto.S1.CoreVC.Calls.Rec
open Bridge Bridge.Emit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {f : Schema.Func} {entry s : State} {p : Cursor} {ρ : Env}
  {xs : List Term} {site : Nat} {goals : List Goal} {args : List Int}

theorem snapshot {e : Expr} (same : Preserves f entry s)
    (ok : readsArgs f.params.length e = true) : eval s none e = eval entry none e := by
  induction e with
  | localVar j => exact same j (of_decide_eq_true ok)
  | lit => rfl
  | bin op a b ih jh =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    simp only [eval,ih l,jh r]
  | neg a ih => simp only [eval,ih ok]
  | _ => contradiction

theorem rank_values {path : Path} {es : List Expr}
    (sc : Scoped path) (live : Realizes path s ρ)
    (code : es.mapM (emitExpr path none) = some xs) :
    xs.map (Term.val ρ) = es.map (value s) := by
  induction es generalizing xs with
  | nil => cases code; rfl
  | cons e es ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at code
    obtain ⟨t,h,ts,more,rfl⟩ := code
    rw [List.map_cons,List.map_cons,ih more]
    have head : value s e = t.val ρ := by simp [value,(source sc h).2 live]
    rw [head]

theorem descent (code : extra f p site xs = some goals) (valid : Valid goals)
    (sc : Scoped p.path) (live : Realizes p.path s ρ) (same : Preserves f entry s)
    (sc' : Scoped (substPath p.path.decls xs))
    (live' : Realizes (substPath p.path.decls xs) (initial args) ρ) :
    Smaller f (initial args) entry := by
  rw [extra] at code
  obtain ⟨es,read,code⟩ := Option.bind_eq_some_iff.mp code
  obtain ⟨good,code⟩ := guard_ok code
  obtain ⟨prior,before,code⟩ := Option.bind_eq_some_iff.mp code
  obtain ⟨next,after,code⟩ := Option.bind_eq_some_iff.mp code
  cases code
  have down := discharge (valid _ List.mem_cons_self) live
  have less := ((Tuple.descent_spec _ _ _).mp down).2
  have saved : es.map (value s) = es.map (value entry) := by
    apply List.map_congr_left
    intro e mem
    have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).2 e mem
    simp only [value,snapshot same ok]
  rw [rank_values sc live before,rank_values sc' live' after,saved] at less
  simpa only [Smaller,components,read,Option.getD_some] using less

variable {ds : Schema.Program} {r : Rank} {i n N : Nat} {c : Site} {q : Report}

theorem invoke_sound (lower : Ready ds r i N f entry)
    (done : invoke ds r i f p site c = some q) :
    Progress f entry n (fun d _ => call (dispatch ds N d) f c) p q := by
  rw [invoke] at done
  obtain ⟨⟨less,index,nonentry⟩,done⟩ := guard_ok done
  obtain ⟨g,atFn,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨b,read,done⟩ := Option.bind_eq_some_iff.mp done
  cases ret : b.ret with
  | flag => rw [ret] at done; contradiction
  | num ty =>
    rw [ret] at done
    obtain ⟨⟨len,dst,_,dest⟩,done⟩ := guard_ok done
    obtain ⟨d,_,done⟩ := Option.bind_eq_some_iff.mp done
    cases orig : d.origin with
    | Source => rw [orig] at done; contradiction
    | Temp temp =>
      rw [orig] at done
      obtain ⟨es,ok,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨xs,args,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨pre,req,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨decr,extraGoal,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨post,ens,done⟩ := Option.bind_eq_some_iff.mp done
      cases done
      refine ⟨List.prefix_append _ _,?_,?_⟩
      · intro sc
        apply after_scope sc
        refine (contract (out := none) (subst_scope sc args (by simp)) ?_ ens).1
        intro t eq
        cases eq
        change p.path.decls.length < (p.path.decls ++ [resultDecl site]).length
        simp
      · intro s ρ sc valid frame live same
        obtain ⟨initially,decreasing⟩ := valid_parts valid
        obtain ⟨vs,values,arity,fit,actual⟩ := admitted_args ok args sc frame live
        have count := arity.trans len
        have sub := subst_scope sc args (Nat.le_refl _)
        have hold := requires_hold initially live
        have pos := (contract (r := none) (out := none) sub (fun _ h => nomatch h) req).2
          actual (fun _ h => nomatch h)
        have accessible : r c.target < r i ∨ (c.target = i ∧ Smaller f (initial vs) entry) := by
          rcases less with small | eq
          · exact .inl small
          · rw [decreaseAt,if_pos eq] at extraGoal
            exact .inr ⟨eq,descent extraGoal decreasing sc live same sub actual⟩
        obtain ⟨t,x,depth,returned,answer⟩ :=
          lower accessible index nonentry atFn read ⟨count,fit,pos.mpr hold⟩
        have range : (Scalar.num ty).fits x := ret ▸ answer.2.1
        obtain ⟨σ,real,same⟩ :=
          after_return (dst := c.dst)
            (name := spelling (p.supply.version c.dst) (sourceOrigin d))
            ret count ens sc live sub actual answer
        refine ⟨_,σ,depth,?_,frame_set frame dest range,?_,real,same⟩
        · intro d m le _
          have success := (stable ds (Nat.le_refl N) le).1 returned
          simp [call,values,success,dest,guard,range]
        · intro j hj
          exact if_neg (by omega : j ≠ c.dst)

end Makoto.S1.CoreVC.Calls.Rec
