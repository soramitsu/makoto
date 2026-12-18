import FlowPath

/-! Modular calls for the decoded word fragment. Substitution reads the
actual arguments in the caller's old path. A return extends the valuation
by two binders, the call result and the new destination version. -/
namespace Makoto.S1.Bridge.Emit

variable {σ : Scope} {s : State} {ρ : Env} {r : Option Term} {v : Option Int}
    {q : Formula} {t : Term} {qs : List Formula} {ts : List Term} {n : Nat}

private theorem op_value (op : Bin) (x y : Term) :
    (opTerm op x y).val ρ = compute op (x.val ρ) (y.val ρ) := by
  cases op <;> rfl

theorem expr_sound
    (vars : ∀ i u, σ i = some u → s i = some (u.val ρ) ∧ wf (u.val ρ))
    (result : ∀ u, r = some u → v = some (u.val ρ) ∧ wf (u.val ρ))
    (compiled : expr σ r q = some t) : defined s v q ∧ t.val ρ = eval s v q := by
  induction q generalizing t with
  | reg i =>
    obtain ⟨eq,w⟩ := vars _ _ compiled
    simp [defined,eval,eq,w]
  | result =>
    obtain ⟨eq,w⟩ := result _ compiled
    simp [defined,eval,eq,w]
  | num i => cases compiled; exact ⟨trivial,rfl⟩
  | binary op a b left right | both a b left right =>
    cases ea : expr σ r a <;> cases eb : expr σ r b <;> simp [expr,ea,eb] at compiled
    subst t
    obtain ⟨d,x⟩ := left ea
    obtain ⟨e,y⟩ := right eb
    refine ⟨⟨d,e⟩,?_⟩
    first | rw [op_value,x,y]; rfl | rw [Term.val,x,y]; rfl

theorem expr_scoped
    (vars : ∀ i u, σ i = some u → Within n u)
    (result : ∀ u, r = some u → Within n u)
    (compiled : expr σ r q = some t) : Within n t := by
  induction q generalizing t with
  | reg i => exact vars i t compiled
  | result => exact result t compiled
  | num i => cases compiled; trivial
  | binary op a b left right =>
    cases ea : expr σ r a <;> cases eb : expr σ r b <;> simp [expr,ea,eb] at compiled
    subst t
    cases op <;> exact ⟨left ea,right eb⟩
  | both a b left right =>
    cases ea : expr σ r a <;> cases eb : expr σ r b <;> simp [expr,ea,eb] at compiled
    subst t
    exact ⟨left ea,right eb⟩

private theorem mapped {A B : Type} {f : A → Option B} {xs : List A} {ys : List B}
    {P : A → Prop} {Q : B → Prop} (compile : xs.mapM f = some ys)
    (each : ∀ x y, f x = some y → (P x ↔ Q y)) :
    (∀ x ∈ xs, P x) ↔ ∀ y ∈ ys, Q y := by
  induction xs generalizing ys with
  | nil => simp at compile; simp [compile]
  | cons x xs ih =>
    cases a : f x <;> cases b : xs.mapM f <;> simp [List.mapM_cons,a,b] at compile
    subst ys
    simp only [List.forall_mem_cons]
    exact and_congr (each _ _ a) (ih b)

theorem expr_list
    (vars : ∀ i u, σ i = some u → s i = some (u.val ρ) ∧ wf (u.val ρ))
    (result : ∀ u, r = some u → v = some (u.val ρ) ∧ wf (u.val ρ))
    (compiled : qs.mapM (expr σ r) = some ts) : clauses s v qs ↔ Holds ts ρ := by
  apply mapped compiled
  intro x y h
  obtain ⟨ok,value⟩ := expr_sound vars result h
  simp [holds,Term.holds,ok,value]

theorem expr_list_scoped
    (vars : ∀ i u, σ i = some u → Within n u)
    (result : ∀ u, r = some u → Within n u)
    (compiled : qs.mapM (expr σ r) = some ts) : ∀ u ∈ ts, Within n u := by
  refine (mapped (P := fun _ => True) compiled ?_).mp (fun _ _ => trivial)
  exact fun _ _ h => iff_of_true trivial (expr_scoped vars result h)

variable {p out : Cursor} {f g : Proc} {site dst j : Nat} {ds : Table} {args : List Arg}

private theorem raised_bundle (f : Proc) (site : Nat) (kind : String)
    (chain : Bool) (xs : List (Term × Nat)) (start : Cursor) :
    let last := xs.foldl (fun t (q,i) =>
      let u := t.raise f site kind q (i+1)
      if chain then u.learn [q] else u) start
    Valid (last.supply.raised.map Prod.snd) →
      Valid (start.supply.raised.map Prod.snd) ∧
      (Fits start.path.decls ρ → Holds start.path.facts ρ → Holds (xs.map Prod.fst) ρ) := by
  induction xs generalizing start with
  | nil => exact fun h => ⟨h,fun _ _ => by simp [Holds]⟩
  | cons pair rest ih =>
    obtain ⟨q,i⟩ := pair
    let raised := start.raise f site kind q (i+1)
    let next := if chain then raised.learn [q] else raised
    intro _ valid
    obtain ⟨before,tail⟩ := ih next valid
    have added : Valid (raised.supply.raised.map Prod.snd) := by
      cases hc : chain <;> simpa [next,hc,Cursor.learn] using before
    simp only [raised,Cursor.raise,List.map_append,List.map_cons,List.map_nil] at added
    refine ⟨fun _ mem => added _ (List.mem_append_left _ mem),?_⟩
    intro fit facts
    have current : q.holds ρ :=
      added _ (List.mem_append_right _ List.mem_cons_self) ρ fit facts
    have all : Holds (rest.map Prod.fst) ρ := by
      apply tail
      · cases hc : chain <;> simpa [next,hc,raised,Cursor.learn,Cursor.raise] using fit
      · cases hc : chain
        · simpa [next,hc,raised,Cursor.raise] using facts
        · simpa [Holds,next,hc,raised,Cursor.learn,Cursor.raise,or_imp,forall_and] using
            (show Holds start.path.facts ρ ∧ q.holds ρ from ⟨facts,current⟩)
    simpa [Holds] using (show q.holds ρ ∧ Holds (rest.map Prod.fst) ρ from ⟨current,all⟩)

theorem bundle_holds {kind : String} {qs : List Term} {chain : Bool}
    (valid : Valid ((bundle p f site kind qs chain).supply.raised.map Prod.snd))
    (fit : Fits p.path.decls ρ) (prior : Holds p.path.facts ρ) : Holds qs ρ := by
  simpa using (raised_bundle f site kind chain qs.zipIdx p valid).2 fit prior

theorem bundle_prior {kind : String} {qs : List Term} {chain : Bool}
    (valid : Valid ((bundle p f site kind qs chain).supply.raised.map Prod.snd)) :
    Valid (p.supply.raised.map Prod.snd) :=
  (raised_bundle (ρ := fun _ => 0) f site kind chain qs.zipIdx p valid).1

private theorem bundle_path (p : Cursor) (f : Proc) (site : Nat) (kind : String)
    (xs : List Term) : (bundle p f site kind xs false).path = p.path := by
  unfold bundle
  induction xs.zipIdx generalizing p with
  | nil => rfl
  | cons a tail ih =>
    rw [List.foldl_cons,ih]
    rfl

variable {path : Path} {a : Arg}

theorem argument_value (real : Realizes path s ρ) (compiled : argument path a = some t) :
    initialized s a = true ∧ t.val ρ = read s a := by
  cases a with
  | reg i =>
    have slot := real.2.2 i t compiled
    simp [initialized,read,slot]
  | num | flag => cases compiled; exact ⟨rfl,rfl⟩

theorem argument_scoped (scope : Scoped path) (compiled : argument path a = some t) :
    Within path.decls.length t := by
  cases a with
  | reg i => exact scope.2 i t compiled
  | num | flag => cases compiled; trivial

private theorem mapped_at {A B : Type} {fn : A → Option B} {xs : List A} {ys : List B}
    (compiled : xs.mapM fn = some ys) {i : Nat} {b : B} (atIndex : ys[i]? = some b) :
    ∃ x, xs[i]? = some x ∧ fn x = some b := by
  induction xs generalizing ys i with
  | nil =>
    simp at compiled
    simp [compiled] at atIndex
  | cons x xs ih =>
    cases a : fn x <;> cases b : xs.mapM fn <;> simp [List.mapM_cons,a,b] at compiled
    subst ys
    cases i with
    | zero => simp at atIndex; subst_vars; exact ⟨x,rfl,a⟩
    | succ j =>
      obtain ⟨u,eq,ok⟩ := ih b (i := j) (by simpa using atIndex)
      exact ⟨u,by simpa using eq,ok⟩

theorem arguments_sound {xs : List Term} (real : Realizes path s ρ)
    (bounded : ∀ a ∈ args, wf (read s a)) (compiled : args.mapM (argument path) = some xs) :
    ∀ i t, xs[i]? = some t → actual s args i = some (t.val ρ) ∧ wf (t.val ρ) := by
  intro i t found
  obtain ⟨a,eq,ok⟩ := mapped_at compiled found
  rw [(argument_value real ok).2]
  exact ⟨by simp [actual,initial,eq],bounded a (List.mem_of_getElem? eq)⟩

private theorem arguments_scoped {xs : List Term} (scope : Scoped path)
    (compiled : args.mapM (argument path) = some xs) (le : path.decls.length ≤ n) :
    ∀ (i : Nat) t, xs[i]? = some t → Within n t := by
  intro _ _ found
  obtain ⟨_,_,ok⟩ := mapped_at compiled found
  exact (argument_scoped scope ok).mono le

private def resumed (p : Path) (site dst : Nat) (name : String) (facts : List Term) : Path :=
  let reply := Term.var p.decls.length
  let value := Term.var (p.decls.length + 1)
  ⟨fun i => if i = dst then some value else p.vars i,
    (p.decls ++ [("cr" ++ toString site,.int)]) ++ [(name,.int)],
    p.facts ++ ([word reply] ++ facts ++ [.eq value reply])⟩

private theorem extract (target : ds[j]? = some (.proc g))
    (done : invoke ds f p site dst j args = some out) :
    ∃ (xs reqs facts : List Term) (name : String),
      kind f dst = some false ∧ args.length = g.arity ∧ args.mapM (argument p.path) = some xs ∧
      g.requires.mapM (expr (fun i => xs[i]?) none) = some reqs ∧
      g.ensures.mapM (expr (fun i => xs[i]?) (some (.var p.path.decls.length))) = some facts ∧
      out.path = resumed p.path site dst name facts ∧
      out.supply.raised = (bundle p f site "precondition" reqs false).supply.raised := by
  by_cases len : args.length = g.arity
  · cases arg : args.mapM (argument p.path) with
    | none => simp [invoke,target,len,arg] at done
    | some xs =>
      cases req : g.requires.mapM (expr (fun i => xs[i]?) none) with
      | none => simp [invoke,target,len,arg,req] at done
      | some qs =>
        simp only [invoke,target,len,arg,req,guard,if_true,Option.pure_def,
          Option.bind_eq_bind,Option.bind_some,bundle_path] at done
        cases decl : f.locals[dst]? with
        | none => simp [alloc,decl] at done
        | some slot =>
          cases flag : slot.isBool with
          | true => simp [alloc,decl,flag] at done; contradiction
          | false =>
            cases effect : g.ensures.mapM (expr (fun i => xs[i]?) (some (.var p.path.decls.length))) with
            | none => simp [alloc,decl,flag,effect] at done
            | some facts =>
              simp [alloc,decl,flag,effect] at done
              subst out
              exact ⟨xs,qs,facts,
                spelling ((bundle p f site "precondition" qs false).supply.version dst) slot.origin,
                by simp [kind,decl,flag],len,rfl,req,effect,by simp [resumed,Cursor.learn],rfl⟩
  · simp [invoke,target,len,guard] at done
    contradiction

theorem invoke_prior (done : invoke ds f p site dst j args = some out)
    (h : Valid (out.supply.raised.map Prod.snd)) :
    Valid (p.supply.raised.map Prod.snd) := by
  cases target : ds[j]? with
  | none => simp [invoke,target] at done
  | some item =>
    cases item with
    | entry | external => simp [invoke,target] at done
    | proc g =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,raised⟩ := extract target done
      rw [raised] at h
      exact bundle_prior h

private theorem scope_after {xs facts : List Term} (name : String) (scope : Scoped p.path)
    (arg : args.mapM (argument p.path) = some xs)
    (effect : g.ensures.mapM (expr (fun i => xs[i]?) (some (.var p.path.decls.length))) =
      some facts) : Scoped (resumed p.path site dst name facts) := by
  let n := (resumed p.path site dst name facts).decls.length
  have size : n = p.path.decls.length + 2 := by simp [n,resumed]
  have longer : p.path.decls.length ≤ n := by omega
  have reply : Within n (.var p.path.decls.length) := by rw [Within]; omega
  have localVar : Within n (.var (p.path.decls.length+1)) := by rw [Within]; omega
  have pre := arguments_scoped scope arg longer
  have postScope : ∀ t ∈ facts, Within n t :=
    expr_list_scoped pre (fun _ h => Option.some.inj h ▸ reply) effect
  constructor
  · intro t mem
    simp only [resumed,List.mem_append,List.mem_singleton] at mem
    rcases mem with old | (rfl | post) | rfl
    · exact (scope.1 _ old).mono longer
    · exact ⟨⟨trivial,reply⟩,⟨reply,trivial⟩⟩
    · exact postScope _ post
    · exact ⟨localVar,reply⟩
  · intro i u eq
    simp only [resumed] at eq
    split at eq
    · cases eq
      exact localVar
    · exact (scope.2 _ _ eq).mono longer

theorem invoke_scoped (done : invoke ds f p site dst j args = some out) (sc : Scoped p.path) :
    p.path.decls <+: out.path.decls ∧ Scoped out.path := by
  cases target : ds[j]? with
  | none => simp [invoke,target] at done
  | some item =>
    cases item with
    | entry | external => simp [invoke,target] at done
    | proc g =>
      obtain ⟨_,_,_,name,_,_,arg,_,effect,path,_⟩ := extract target done
      rw [path]
      exact ⟨(List.prefix_append _ _).trans (List.prefix_append _ _),
        scope_after name sc arg effect⟩

private theorem realizes_after {xs facts : List Term} (name : String)
    (real : Realizes p.path s ρ) (scope : Scoped p.path)
    (bounded : ∀ a ∈ args, wf (read s a))
    (arg : args.mapM (argument p.path) = some xs)
    (effect : g.ensures.mapM (expr (fun i => xs[i]?) (some (.var p.path.decls.length))) =
      some facts) (x : Int) (postcondition : post g (actual s args) x) :
    ∃ θ : Env, (∀ i, i < p.path.decls.length → ρ i = θ i) ∧
      Realizes (resumed p.path site dst name facts) (set s dst x) θ := by
  let θ : Env := fun i => if i < p.path.decls.length then ρ i else x
  have same : ∀ i, i < p.path.decls.length → ρ i = θ i := fun _ hi => (if_pos hi).symm
  have old := real.stable scope same
  have result : (Term.var p.path.decls.length).val θ = x := by simp [Term.val,θ]
  have assigned : (Term.var (p.path.decls.length+1)).val θ = x :=
    if_neg (show ¬ p.path.decls.length + 1 < p.path.decls.length by omega)
  have postFacts : Holds facts θ := by
    apply (expr_list (v := some x) (arguments_sound old bounded arg) _ effect).mp postcondition.2
    intro u eq
    cases eq
    rw [result]
    exact ⟨rfl,postcondition.1⟩
  refine ⟨θ,same,(old.1.appendInt _).appendInt _,?_,?_⟩
  · intro t mem
    simp only [resumed,List.mem_append,List.mem_singleton] at mem
    rcases mem with prior | (rfl | post) | rfl
    · exact old.2.1 _ prior
    · simpa [Term.holds,word,Term.val,θ,wf] using postcondition.1
    · exact postFacts _ post
    · rw [Term.holds,Term.val,assigned,result]
      simp
  · intro i t eq
    simp only [resumed] at eq
    split at eq
    · rename_i h
      cases eq
      simp [set,h,assigned]
    · rename_i ne
      simpa [set,ne] using old.2.2 _ _ eq

/-- Transfer actual arguments, requirements and the fresh reply through
the successful generator, for any number of arguments and clauses. Each
hypothesis is about the incoming frame or the emitted obligations. -/
theorem invoke_sound (target : ds[j]? = some (.proc g))
    (done : invoke ds f p site dst j args = some out)
    (valid : Valid (out.supply.raised.map Prod.snd))
    (real : Realizes p.path s ρ) (scope : Scoped p.path)
    (bounded : ∀ a ∈ args, wf (read s a)) :
    args.length = g.arity ∧ pre g (actual s args) ∧ Scoped out.path ∧
      ∀ x, post g (actual s args) x → ∃ θ : Env,
        (∀ i, i < p.path.decls.length → ρ i = θ i) ∧
        Realizes out.path (set s dst x) θ := by
  obtain ⟨xs,reqs,facts,name,_,len,arg,req,effect,path,raised⟩ := extract target done
  rw [raised] at valid
  rw [path]
  have prior := bundle_holds valid real.1 real.2.1
  refine ⟨len,⟨args.map (read s),rfl,by simpa using len,?_,?_⟩,
    scope_after name scope arg effect,realizes_after name real scope bounded arg effect⟩
  · intro x mem
    obtain ⟨a,atArg,rfl⟩ := List.mem_map.mp mem
    exact bounded a atArg
  · exact (expr_list (arguments_sound real bounded arg) (by simp) req).mpr prior

/-- A continuation verified for each realized return gives the actual
decoded call rule for a callee of lower call-graph priority. -/
theorem invoke_wp {id : Nat} {caller : Nat × State} {Q : Post State Int}
    (target : ds[j]? = some (.proc g)) (order : priority ds j < priority ds caller.1)
    (done : invoke ds f p site dst j args = some out)
    (valid : Valid (out.supply.raised.map Prod.snd))
    (real : Realizes p.path s ρ) (scope : Scoped p.path)
    (ok : callOK f s dst args)
    (after : ∀ x θ, (∀ i, i < p.path.decls.length → ρ i = θ i) →
      Realizes out.path (set s dst x) θ → Q (set s dst x) .next) :
    wp (program ds) caller (code ds id f (.call site dst j args)) Q s := by
  obtain ⟨len,adm,_,extend⟩ := invoke_sound target done valid real scope (fun a m => (ok.2 a m).2.2)
  rw [wp_call target]
  refine ⟨ok,len,adm,.inl order,?_⟩
  intro v returned
  obtain ⟨θ,same,extended⟩ := extend v returned
  exact after v θ same extended

-- Static argument checks emitted by the decoded word-only call fragment.
def WordArg (f : Proc) : Arg → Prop
  | .reg i => kind f i = some false
  | .num k => wf k
  | .flag _ => False

private theorem word_argument (typed : Typed f s) (real : Realizes path s ρ)
    (input : WordArg f a) (compiled : argument path a = some t) : good f s a false := by
  cases a with
  | flag => contradiction
  | num => exact ⟨rfl,rfl,input⟩
  | reg i =>
    have assigned := real.2.2 i t compiled
    obtain ⟨b,ty,bound⟩ := typed _ _ assigned
    change kind f i = some false at input
    cases Option.some.inj (ty.symm.trans input)
    exact ⟨by simp [initialized,assigned],input,by simpa [read,assigned] using bound⟩

theorem invoke_typed (target : ds[j]? = some (.proc g))
    (done : invoke ds f p site dst j args = some out)
    (valid : Valid (out.supply.raised.map Prod.snd))
    (real : Realizes p.path s ρ) (scope : Scoped p.path)
    (typed : Typed f s) (words : ∀ a ∈ args, WordArg f a) :
    callOK f s dst args ∧ args.length = g.arity ∧ pre g (actual s args) ∧ Scoped out.path ∧
      ∀ x, post g (actual s args) x → Typed f (set s dst x) ∧ ∃ θ : Env,
        (∀ i, i < p.path.decls.length → ρ i = θ i) ∧ Realizes out.path (set s dst x) θ := by
  obtain ⟨xs,_,_,_,ty,_,arg,_⟩ := extract target done
  have ready : ∀ a ∈ args, good f s a false := by
    have all : ∀ a ∈ args, WordArg f a → good f s a false :=
      (mapped (Q := fun _ => True) arg (fun _ _ eq =>
        iff_true_intro (fun word => word_argument typed real word eq))).mpr (fun _ _ => trivial)
    exact fun a m => all a m (words a m)
  obtain ⟨len,adm,scopeOut,extend⟩ :=
    invoke_sound target done valid real scope (fun a m => (ready a m).2.2)
  refine ⟨⟨ty,ready⟩,len,adm,scopeOut,fun x ok => ⟨?_,extend x ok⟩⟩
  intro i y slot
  by_cases same : i = dst
  · subst i
    simp [set] at slot
    subst y
    exact ⟨false,ty,ok.1⟩
  · exact typed i y (by simpa [set,same] using slot)

namespace CallControls

private def pair : Proc :=
  ⟨"pair", [⟨.source "x" 0,false⟩,⟨.source "y" 0,false⟩], 2,
   [.binary .lt (.reg 0) (.reg 1)], [.binary .eq .result (.reg 0)], .ret 0 (.reg 0),none⟩

private def caller : Proc :=
  ⟨"caller", [⟨.temp 0,false⟩], 0, [], [],
    .seq (.call 0 0 0 [.num 1,.num 2]) (.ret 1 (.reg 0)),none⟩

private def attempt (x y : Nat) :=
  invoke [.proc pair,.proc caller] caller {} 0 0 0 [.num x,.num y]

-- Both calls translate. Only the caller passing 1,2 in order may assume
-- the callee's result clause.
theorem ordered : ∃ u, attempt 1 2 = some u ∧ Valid (u.supply.raised.map Prod.snd) := by
  refine ⟨_,rfl,?_⟩
  apply valid_cons
  · intro _ _ _
    rfl
  · simp [Valid]

theorem swapped : ∃ u, attempt 2 1 = some u ∧ ¬ Valid (u.supply.raised.map Prod.snd) := by
  cases h : attempt 2 1 with
  | none => contradiction
  | some u =>
    refine ⟨u,rfl,?_⟩
    intro valid
    have real : Realizes ({} : Cursor).path (initial []) (fun _ => 0) :=
      ⟨trivial,by simp [Holds],by simp⟩
    have scope : Scoped ({} : Cursor).path := ⟨by simp,by simp⟩
    unfold attempt at h
    have target : ([Item.proc pair,.proc caller])[0]? = some (.proc pair) := rfl
    have adm := (invoke_sound target h valid real scope
      (by simp [read,wf])).2.1
    obtain ⟨_,_,_,_,req⟩ := adm
    have bad := req _ List.mem_cons_self
    have impossible : (0 : Int) = 1 := bad.2
    contradiction

end CallControls

end Makoto.S1.Bridge.Emit
