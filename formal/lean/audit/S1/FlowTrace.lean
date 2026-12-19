import FlowLoop
import FlowJoin

namespace Makoto.S1.Bridge.Emit

variable {ds : Table} {f : Proc} {p q : Cursor} {site : Nat} {cmd : Stmt}
    {exit : Option Path} {u : Supply} {head body : Stmt} {test : Arg}
    {qs : List Formula} {rank : List Formula}

def Proved (w : Supply) := Valid (w.raised.map Prod.snd)

theorem prior_raise {kind : String} {t : Term}
    (ok : Proved (p.raise f site kind t).supply) : Proved p.supply := by
  intro g m
  apply ok
  simp only [Cursor.raise,List.map_append]
  exact List.mem_append_left _ m

theorem write_raised {d : Nat} {t : Option Term}
    (done : write p f d t = some q) : q.supply.raised = p.supply.raised := by
  cases h : f.locals[d]? with
  | none => simp [write,alloc,h] at done
  | some slot =>
    cases v : slot.isBool <;> simp [write,alloc,h,v] at done <;> subst q <;> rfl

theorem cutBy_raised {mark : Nat → Bool} (done : cutBy f p mark = some q) :
    q.supply.raised = p.supply.raised := by
  let change := fun i => mark i && (p.path.vars i).isSome
  suffices aux : ∀ (ls : List Nat) (start : Cursor),
      ls.foldlM (fun t i => if change i then write t f i none else some t) start = some q →
        q.supply.raised = start.supply.raised from aux _ p done
  intro ls
  induction ls with
  | nil => intro start eq; cases Option.some.inj eq; rfl
  | cons i rest ih =>
    intro start eq
    simp only [List.foldlM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at eq
    obtain ⟨t,step,more⟩ := eq
    rw [ih _ more]
    split at step
    · exact write_raised step
    · cases Option.some.inj step; rfl

theorem cut_raised (done : cut f p head body = some q) :
    q.supply.raised = p.supply.raised :=
  cutBy_raised (mark := fun i => writes i head || writes i body) done

theorem prior_back {ts : List Term} {old now : List Term}
    (ok : Proved (backEdge p f site ts old now).supply) : Proved p.supply :=
  bundle_prior (prior_raise (p := bundle p f site "invariant_preserved" ts true)
    (f := f) (site := site) (kind := "termination")
    (t := Tuple.descent now old) ok)

-- Keep successful paths and the exact cursor passed to each child.
-- This discharges the local validity premise from the enclosing run.
theorem loop_parts (done : run ds f (.loop site head test qs rank body) p = some (exit,u)) :
    ∃ entry fresh assumptions old h w value back z invariants now,
      qs.mapM (expr p.path.vars none) = some entry ∧
      cut f ⟨p.path,(bundle p f site "invariant_entry" entry true).supply⟩ head body = some fresh ∧
      qs.mapM (expr fresh.path.vars none) = some assumptions ∧
      rank.mapM (expr fresh.path.vars none) = some old ∧
      run ds f head (fresh.learn assumptions) = some (some h,w) ∧
      argument h test = some value ∧
      run ds f body ((Cursor.mk h w).learn [.eq value (.bool true)]) = some (some back,z) ∧
      qs.mapM (expr back.vars none) = some invariants ∧
      rank.mapM (expr back.vars none) = some now ∧
      exit = some ((Cursor.mk h w).learn [.eq value (.bool false)]).path ∧
      u = (backEdge ⟨back,z⟩ f site invariants old now).supply := by
  simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at done
  obtain ⟨entry,a,fresh,b,invs,c,old,d,⟨_|h,w⟩,e,more⟩ := done
  · contradiction
  simp only [Option.bind_eq_some_iff] at more
  obtain ⟨value,m,⟨_|back,z⟩,r,last⟩ := more
  · contradiction
  simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at last
  obtain ⟨invariants,y,now,x,t,v⟩ := last
  exact ⟨entry,fresh,invs,old,h,w,value,back,z,invariants,now,a,b,c,d,e,m,r,y,x,t.symm,v.symm⟩

private theorem insert_mem {a b : Nat × Goal} {xs : List (Nat × Goal)} :
    a ∈ insertSite b xs ↔ a = b ∨ a ∈ xs := by
  induction xs with
  | nil => simp [insertSite]
  | cons x xs ih =>
    rw [insertSite]
    split <;> simp [ih,or_left_comm]

theorem order_mem {a : Nat × Goal} {xs : List (Nat × Goal)} :
    a ∈ xs.foldr insertSite [] ↔ a ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons,insert_mem,ih,List.mem_cons]

private theorem selected {xs : Table} {parts : List (List Goal)}
    (out : xs.mapM (item ds) = some parts) (m : Item.proc f ∈ xs)
    (all : Valid parts.flatten) : ∃ gs, item ds (.proc f) = some gs ∧ Valid gs := by
  induction xs generalizing parts with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at out
    obtain ⟨gs,first,rest,more,rfl⟩ := out
    rw [List.flatten_cons] at all
    rcases List.mem_cons.mp m with eq | mem
    · subst x
      exact ⟨_,first,fun _ h => all _ (List.mem_append_left _ h)⟩
    · exact ih more mem (fun _ h => all _ (List.mem_append_right _ h))

theorem procedure_goals {gs : List Goal}
    (seen : generate ds = some gs) (valid : Valid gs) (mem : Item.proc f ∈ ds) :
    ∃ t reqs w,
      (List.range f.arity).foldlM (fun s i => write s f i none) {} = some t ∧
      f.requires.mapM (expr t.path.vars none) = some reqs ∧
      run ds f f.body (t.learn reqs) = some (none,w) ∧ Proved w := by
  simp only [generate,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at seen
  obtain ⟨parts,read,rfl⟩ := seen
  obtain ⟨rows,done,ok⟩ := selected read mem valid
  simp only [item,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at done
  obtain ⟨t,init,reqs,compiled,⟨out,w⟩,executed,stored⟩ := done
  cases out with
  | some _ => contradiction
  | none =>
    cases stored
    refine ⟨t,reqs,w,init,compiled,executed,?_⟩
    intro g m
    apply ok
    simpa only [List.mem_map,order_mem] using m

private theorem prior_write {d : Nat} {value : Term} (done : write p f d (some value) = some q)
    (ok : Proved q.supply) : Proved p.supply := by
  unfold Proved at *
  rwa [write_raised done] at ok

theorem seq_parts {a b : Stmt}
    (done : run ds f (.seq a b) p = some (exit,u)) :
    ∃ m w, run ds f a p = some (some m,w) ∧ run ds f b ⟨m,w⟩ = some (exit,u) := by
  rw [run] at done
  obtain ⟨⟨_|m,w⟩,first,second⟩ := Option.bind_eq_some_iff.mp done
  · contradiction
  exact ⟨m,w,first,second⟩

theorem branch_parts {a b : Stmt}
    (done : run ds f (.branch site test a b) p = some (exit,u)) :
    ∃ v l w r z, argument p.path test = some v ∧
      run ds f a (p.learn [.eq v (.bool true)]) = some (l,w) ∧
      run ds f b ⟨(p.learn [.eq v (.bool false)]).path,w⟩ = some (r,z) ∧
      u.raised = z.raised ∧
      ((l = none ∧ r = none ∧ exit = none) ∨
       ∃ left right out, l = some left ∧ r = some right ∧ exit = some out.path ∧
         merge f p.path (.eq v (.bool true)) (.eq v (.bool false)) ⟨left,w⟩ ⟨right,z⟩ = some out) := by
  simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at done
  obtain ⟨v,arg,⟨left,w⟩,aok,more⟩ := done
  obtain ⟨⟨right,z⟩,bok,last⟩ := more
  refine ⟨v,left,w,right,z,arg,aok,bok,?_⟩
  cases left <;> cases right
  · cases last
    exact ⟨rfl,.inl ⟨rfl,rfl,rfl⟩⟩
  · contradiction
  · contradiction
  · obtain ⟨out,merged,result⟩ := Option.bind_eq_some_iff.mp last
    cases result
    exact ⟨merge_raised merged,.inr ⟨_,_,out,rfl,rfl,rfl,merged⟩⟩

theorem run_prior (done : run ds f cmd p = some (exit,u)) (ok : Proved u) :
    Proved p.supply := by
  induction cmd generalizing p exit u with
  | skip => cases done; exact ok
  | brk | cont => contradiction
  | seq a b left right =>
    obtain ⟨_,_,first,last⟩ := seq_parts done
    exact left first (right last ok)
  | put =>
    simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at done
    obtain ⟨_,_,_,update,_,rfl⟩ := done
    exact prior_write update ok
  | binary i d op x y =>
    cases op <;>
      simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
        Prod.mk.injEq] at done <;>
      obtain ⟨a,_,b,_,t,stored,_,rfl⟩ := done
    all_goals
      have earlier := prior_write stored ok
      first | exact earlier | exact prior_raise earlier
  | check =>
    simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at done
    obtain ⟨claim,_,_,rfl⟩ := done
    exact prior_raise ok
  | ret =>
    simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at done
    obtain ⟨_,_,_,_,_,rfl⟩ := done
    exact bundle_prior ok
  | call =>
    simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at done
    obtain ⟨_,call,_,rfl⟩ := done
    exact invoke_prior call ok
  | branch _ _ _ _ left right =>
    obtain ⟨_,_,_,_,_,_,first,last,h,_⟩ := branch_parts done
    unfold Proved at ok
    rw [h] at ok
    have start := left first (right last ok)
    exact start
  | loop site head test qs rank body first last =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,split,_,_,h,_,b,_,_,_,rfl⟩ := loop_parts done
    have kept := first h (last b (prior_back ok))
    simp only [Proved,Cursor.learn] at kept
    rw [cut_raised split] at kept
    exact bundle_prior kept

theorem branch_goals {a b : Stmt}
    (done : run ds f (.branch site test a b) p = some (exit,u)) (ok : Proved u) :
    ∃ v l w r z, argument p.path test = some v ∧
      run ds f a (p.learn [.eq v (.bool true)]) = some (l,w) ∧ Proved w ∧
      run ds f b ⟨(p.learn [.eq v (.bool false)]).path,w⟩ = some (r,z) ∧ Proved z := by
  obtain ⟨v,l,w,r,z,arg,left,right,eq,_⟩ := branch_parts done
  unfold Proved at ok
  rw [eq] at ok
  exact ⟨v,l,w,r,z,arg,left,run_prior right ok,right,ok⟩

theorem loop_goals (done : run ds f (.loop site head test qs rank body) p = some (exit,u))
    (ok : Proved u) :
    ∃ entry fresh assumptions old h w value back z invariants now,
      qs.mapM (expr p.path.vars none) = some entry ∧
      Proved (bundle p f site "invariant_entry" entry true).supply ∧
      cut f ⟨p.path,(bundle p f site "invariant_entry" entry true).supply⟩ head body = some fresh ∧
      qs.mapM (expr fresh.path.vars none) = some assumptions ∧
      rank.mapM (expr fresh.path.vars none) = some old ∧
      run ds f head (fresh.learn assumptions) = some (some h,w) ∧ Proved w ∧
      argument h test = some value ∧
      run ds f body ((Cursor.mk h w).learn [.eq value (.bool true)]) = some (some back,z) ∧
      Proved z ∧ qs.mapM (expr back.vars none) = some invariants ∧
      rank.mapM (expr back.vars none) = some now ∧
      Proved (backEdge ⟨back,z⟩ f site invariants old now).supply ∧
      exit = some ((Cursor.mk h w).learn [.eq value (.bool false)]).path := by
  obtain ⟨entry,fresh,assumptions,old,h,w,value,back,z,invariants,now,
    compiled,split,qsok,rankok,first,arg,last,next,after,eq,rfl⟩ := loop_parts done
  have zOk := prior_back ok
  have wOk := run_prior last zOk
  have eOk := run_prior first wOk
  simp only [Proved,Cursor.learn] at eOk
  rw [cut_raised split] at eOk
  exact ⟨entry,fresh,assumptions,old,h,w,value,back,z,invariants,now,
    compiled,eOk,split,qsok,rankok,first,wOk,arg,last,zOk,next,after,ok,eq⟩

theorem checked_input {s : State} {ρ : Env}
    (done : run ds f (.loop site head test qs rank body) p = some (exit,u))
    (ok : Proved u) (typed : Typed f s) (real : Realizes p.path s ρ) :
    clauses s none qs := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,invs,start,_⟩ := loop_goals done ok
  exact loop_entry typed real invs start

theorem call_goals {dst j : Nat} {args : List Arg}
    (done : run ds f (.call site dst j args) p = some (exit,u)) (ok : Proved u) :
    ∃ out, invoke ds f p site dst j args = some out ∧ exit = some out.path ∧
      Proved out.supply := by
  simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at done
  obtain ⟨out,step,eq,rfl⟩ := done
  exact ⟨out,step,eq.symm,ok⟩

end Makoto.S1.Bridge.Emit
