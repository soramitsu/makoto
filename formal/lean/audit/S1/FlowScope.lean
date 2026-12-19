import FlowTrace

/-! Static scope preservation also applies to unreachable branches. -/
namespace Makoto.S1.Bridge.Emit

variable {p out : Cursor} {f : Proc} {dst : Nat}

theorem learn_scoped {ts : List Term} (sc : Scoped p.path)
    (extra : ∀ t ∈ ts, Within p.path.decls.length t) : Scoped (p.learn ts).path := by
  refine ⟨?_,sc.2⟩
  intro t m
  exact (List.mem_append.mp m).elim (sc.1 _) (extra _)

theorem guard_scoped {v : Term} {b : Bool} (sc : Scoped p.path)
    (sv : Within p.path.decls.length v) : Scoped (p.learn [.eq v (.bool b)]).path := by
  apply learn_scoped sc
  intro t m
  cases List.mem_singleton.mp m
  exact ⟨sv,trivial⟩

theorem write_scope {value : Option Term} (done : write p f dst value = some out)
    (sc : Scoped p.path) (sv : ∀ t, value = some t → Within p.path.decls.length t) :
    p.path.decls <+: out.path.decls ∧ Scoped out.path := by
  cases h : f.locals[dst]? with
  | none => simp [write,alloc,h] at done
  | some slot =>
    let n := p.path.decls.length
    let vars := fun i => if i = dst then some (Term.var n) else p.path.vars i
    have old : ∀ t ∈ p.path.facts, Within (n+1) t :=
      fun t m => (sc.1 t m).mono (Nat.le_succ _)
    have new : ∀ i t, vars i = some t → Within (n+1) t := by
      intro i t m
      unfold vars at m
      split at m
      · cases m
        exact Nat.lt_succ_self _
      · exact (sc.2 i t m).mono (Nat.le_succ _)
    have added : ∀ t ∈ (value.map (Term.eq (.var n))).toList, Within (n+1) t := by
      intro t m
      cases value with
      | none => contradiction
      | some u =>
        cases List.mem_singleton.mp m
        exact ⟨Nat.lt_succ_self _,(sv u rfl).mono (Nat.le_succ _)⟩
    have all : ∀ t ∈ p.path.facts ++ (value.map (Term.eq (.var n))).toList, Within (n+1) t :=
      fun t m => (List.mem_append.mp m).elim (old t) (added t)
    have wordScope : Within (n+1) (word (.var n)) := by simp [word,Within]
    cases b : slot.isBool <;> simp [write,alloc,h,b] at done <;> subst out
    · refine ⟨List.prefix_append _ _,⟨?_,?_⟩⟩
      · intro t m
        simp only [Cursor.learn,List.length_append,List.length_singleton]
        rcases List.mem_append.mp m with before | last
        · exact all t before
        · cases List.mem_singleton.mp last
          exact wordScope
      · simp only [Cursor.learn,List.length_append,List.length_singleton]
        exact new
    · refine ⟨List.prefix_append _ _,?_⟩
      simp only [Cursor.learn,Scoped,List.length_append,List.length_singleton]
      exact ⟨all,new⟩

theorem cutBy_scope {mark : Nat → Bool} (done : cutBy f p mark = some out)
    (sc : Scoped p.path) : p.path.decls <+: out.path.decls ∧ Scoped out.path := by
  let change := fun i => mark i && (p.path.vars i).isSome
  suffices aux : ∀ (indices : List Nat) (t : Cursor),
      indices.foldlM (fun u i => if change i then write u f i none else some u) t = some out →
        Scoped t.path → t.path.decls <+: out.path.decls ∧ Scoped out.path from aux _ p done sc
  intro indices
  induction indices with
  | nil =>
    intro t eq scope
    cases Option.some.inj eq
    exact ⟨List.prefix_refl _,scope⟩
  | cons i rest ih =>
    intro t eq scope
    rw [List.foldlM_cons] at eq
    obtain ⟨u,step,more⟩ := Option.bind_eq_some_iff.mp eq
    split at step
    · obtain ⟨le,ready⟩ := write_scope step scope (by simp)
      obtain ⟨pr,last⟩ := ih u more ready
      exact ⟨le.trans pr,last⟩
    · cases Option.some.inj step
      exact ih t more scope

theorem cut_scope {head body : Stmt} (done : cut f p head body = some out)
    (sc : Scoped p.path) : p.path.decls <+: out.path.decls ∧ Scoped out.path :=
  cutBy_scope (mark := fun i => writes i head || writes i body) done sc

theorem run_scoped {ds : Table} {cmd : Stmt} {q : Path} {u : Supply}
    (done : run ds f cmd p = some (some q,u)) (sc : Scoped p.path) :
    p.path.decls <+: q.decls ∧ Scoped q := by
  induction cmd generalizing p q u with
  | skip => cases done; exact ⟨List.prefix_refl _,sc⟩
  | brk | cont => contradiction
  | ret =>
    simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at done
    obtain ⟨_,_,_,_,bad⟩ := done
    cases bad
  | seq _ _ left right =>
    obtain ⟨_,_,first,last⟩ := seq_parts done
    obtain ⟨le,ready⟩ := left first sc
    obtain ⟨pr,live⟩ := right last ready
    exact ⟨le.trans pr,live⟩
  | put =>
    simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at done
    obtain ⟨_,m,_,update,rfl,rfl⟩ := done
    exact write_scope update sc (fun _ h => Option.some.inj h ▸ argument_scoped sc m)
  | binary i d op a b =>
    cases op <;>
      simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
        Prod.mk.injEq] at done <;>
      obtain ⟨_,x,_,y,_,update,rfl,rfl⟩ := done
    all_goals
      apply write_scope update sc
      intro v h
      cases h
      exact ⟨argument_scoped sc x,argument_scoped sc y⟩
  | check =>
    simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at done
    obtain ⟨v,m,rfl,rfl⟩ := done
    refine ⟨List.prefix_refl _,learn_scoped sc ?_⟩
    intro t eq
    cases List.mem_singleton.mp eq
    exact expr_scoped sc.2 (by simp) m
  | call =>
    simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at done
    obtain ⟨_,m,rfl,rfl⟩ := done
    exact invoke_scoped m sc
  | branch _ _ _ _ left right =>
    obtain ⟨v,_,w,_,_,test,l,r,_,exits⟩ := branch_parts done
    rcases exits with bad | ⟨a,b,t,rfl,rfl,eq,merged⟩
    · cases bad.2.2
    cases eq
    have sv := argument_scoped sc test
    obtain ⟨pl,sl⟩ := left l (guard_scoped sc sv)
    obtain ⟨pr,sr⟩ := right r (guard_scoped (p := ⟨p.path,w⟩) sc sv)
    exact ⟨merge_prefix merged pl,merge_scoped merged sc sl sr ⟨sv,trivial⟩ ⟨sv,trivial⟩ pl pr⟩
  | loop _ _ _ _ _ _ head _ =>
    obtain ⟨_,_,_,_,_,w,_,_,_,_,_,_,split,m,_,h,test,_,_,_,eq,_⟩ := loop_parts done
    cases eq
    obtain ⟨pl,ready⟩ := cut_scope split sc
    obtain ⟨pr,live⟩ := head h (learn_scoped ready (expr_list_scoped ready.2 (by simp) m))
    exact ⟨pl.trans pr,guard_scoped (p := ⟨_,w⟩) live (argument_scoped live test)⟩

end Makoto.S1.Bridge.Emit
