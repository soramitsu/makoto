import DataGoalAll

/-! Valid obligations make a program correct. The first theorem needs all of
    them except termination. The second needs all and gives a bound. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable [Meaning]

variable {ℓ : Nat → Nat}
variable {p : Program} {f : Func} {args : List Value} {gs : List Obligation} {b : Budget} {n fid : Nat}
variable {c z : Config Window} {s t : Store} {why : Fault} {bytes : List UInt8} {ρ : Valuation} {k : Nat}

open Classical in
/-- The parameters have the values of the arguments. Every other variable has
    some value of its carrier. -/
noncomputable def seed (p : Program) (args : List Value) : Valuation
  | .free l ty =>
    if Fit p false ty (inputs args l) then inputs args l
    else if h : ∃ d, Fit p false ty d then Classical.choose h else .unit
  | .bound _ => .unit

theorem seeded : Typed p (seed p args) := by
  intro l ty d fit
  simp only [seed]
  split
  · assumption
  · rw [dif_pos ⟨d,fit⟩]; exact Classical.choose_spec (⟨d,fit⟩ : ∃ d, Fit p false ty d)

theorem paramsAt {ds : List LocalDecl} {m l : Nat} : (params ds m)[l]? = (ds[l]?).map fun d => ⟨m+l,d.ty,.version (m+l) 0⟩ := by
  induction ds generalizing m l with
  | nil => simp [params]
  | cons d ds ih =>
    cases l with
    | zero => simp [params]
    | succ l => simp only [params,List.getElem?_cons_succ,ih,show m+1+l = m+(l+1) by omega]

theorem shapesAt {xs : List Var} {ws : List Term} (ok : shapes p xs = some ws) :
    ∀ w ∈ ws, ∃ x ∈ xs, ∃ vs, wf p x.ty (.var x.name) = some vs ∧ w ∈ vs := by
  induction xs generalizing ws with
  | nil => simp only [shapes,Option.some.injEq] at ok; subst ok; simp
  | cons x xs ih =>
    simp only [shapes,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨vs,one,us,rest,rfl⟩ := ok
    intro w inside
    rcases List.mem_append.mp inside with inside | inside
    · exact ⟨x,.head _,vs,one,inside⟩
    · obtain ⟨y,m,all⟩ := ih rest w inside
      exact ⟨y,.tail _ m,all⟩

theorem shapesAll {xs : List Var} {ws : List Term} (ok : shapes p xs = some ws) :
    ∀ x ∈ xs, ∃ vs, wf p x.ty (.var x.name) = some vs := by
  induction xs generalizing ws with
  | nil => simp
  | cons x xs ih =>
    simp only [shapes,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨vs,one,us,rest,rfl⟩ := ok
    intro y inside
    rcases List.mem_cons.mp inside with rfl | inside
    · exact ⟨vs,one⟩
    · exact ih rest y inside

/-- A term of the initial state is a parameter. -/
theorem starting {σ : Sym} (ok : start p f = some σ) {l : Nat} {a : Term}
    (at' : (σ.cur[l]?).join = some a) : ∃ d, f.locals[l]? = some d ∧ l < f.params.length ∧ a = .var (.free l d.ty) := by
  simp only [start,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨ws,_,rfl⟩ := ok
  rw [List.getElem?_append] at at'
  split at at'
  · rename_i lt
    rw [List.getElem?_map,paramsAt,List.getElem?_take] at at'
    split at at'
    · rename_i lt
      cases decl : f.locals[l]? with
      | none => simp [decl] at at'
      | some d =>
        simp only [decl,Option.map_some,Option.join_some,Option.some.injEq,Var.name,Nat.zero_add] at at'
        exact ⟨d,rfl,lt,at'.symm⟩
    · simp at at'
  · rw [List.getElem?_replicate] at at'
    split at at' <;> simp at at'

/-- Complete arguments of the parameter types. -/
structure Suits (p : Program) (f : Func) (args : List Value) : Prop where
  count : args.length = f.params.length
  typed : ∀ (i : Nat) v d, args[i]? = some v → f.locals[i]? = some d → Static.Has p false d.ty v
  live : ∀ v ∈ args, v.live = true

/-- Without slices there is no length to check. -/
theorem Within.flat (plain : (f.locals.all fun d => stored d.ty) = true) : Within p f args := by
  intro k v d ty _ decl eq
  have := List.all_eq_true.mp plain d (List.mem_of_getElem? decl)
  rw [eq] at this; cases this

theorem suits (good : Static.Admissible p f args) : Suits p f args :=
  ⟨good.count,fun i v d a b => Static.fitsHas (good.typed i v d a b),good.live⟩

/-- The initial store is a store of the initial symbolic state. -/
theorem starts' {σ : Sym} (ok : start p f = some σ) (good : Suits p f args) (short : Within p f args) (shape : typed p f s = true)
    (first : s.locals = args ++ List.replicate (f.locals.length - args.length) empty) :
    Holds p f (fun l => (inputs args l).children.length) (seed p args) σ s ∧ Past p σ.cur (inputs args) (seed p args) := by
  have fits : ∀ l d, f.locals[l]? = some d → l < f.params.length → ∃ v, args[l]? = some v ∧ inputs args l = image v ∧
      Static.Has p false d.ty v ∧ v.live = true := by
    intro l d decl lt
    have lt : l < args.length := by rw [good.count]; exact lt
    have here := List.getElem?_eq_getElem lt
    exact ⟨_,here,by simp [inputs,here],good.typed l _ d here decl,good.live _ (List.getElem_mem lt)⟩
  have known : ∀ l d, f.locals[l]? = some d → l < f.params.length → ∃ vs, wf p d.ty (.var (.free l d.ty)) = some vs := by
    intro l d decl lt
    simp only [start,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨ws,shapes,_⟩ := ok
    have at' : (params (f.locals.take f.params.length) 0)[l]? = some ⟨l,d.ty,.version l 0⟩ := by
      rw [paramsAt,List.getElem?_take_of_lt lt,decl]; simp
    exact shapesAll shapes _ (List.mem_of_getElem? at')
  have value : ∀ l d, f.locals[l]? = some d → l < f.params.length →
      Fit p true d.ty (inputs args l) ∧ seed p args (.free l d.ty) = inputs args l := by
    intro l d decl lt
    obtain ⟨v,at',eq,has,live⟩ := fits l d decl lt
    obtain ⟨vs,known⟩ := known l d decl lt
    have fit : Fit p true d.ty (inputs args l) := by
      rw [eq]; exact fitting known (Static.widen has) live (imageSees has) fun t same => short l v d t at' decl same
    exact ⟨fit,by simp only [seed]; rw [if_pos fit.loose]⟩
  have term : ∀ l (d : LocalDecl), f.locals[l]? = some d → l < f.params.length →
      (Term.var (.free l d.ty)).val p (seed p args) = inputs args l := by
    intro l d decl lt
    rw [← (value l d decl lt).2]; rfl
  refine ⟨⟨seeded,?_,?_,shape,?_⟩,?_⟩
  · have whole := ok
    simp only [start,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨ws,shapes,rfl⟩ := ok
    intro w inside
    obtain ⟨x,member,vs,known,inside⟩ := shapesAt shapes w inside
    obtain ⟨l,at'⟩ := List.mem_iff_getElem?.mp member
    rw [paramsAt,List.getElem?_take] at at'
    split at at' <;> rename_i lt
    · cases decl : f.locals[l]? with
      | none => simp [decl] at at'
      | some d =>
        simp only [decl,Option.map_some,Option.some.injEq,Nat.zero_add] at at'
        subst at'
        refine wfHolds known rfl ?_ w inside
        show Fit p true d.ty ((Term.var (.free l d.ty)).val p _)
        rw [term l d decl lt]
        exact (value l d decl lt).1
    · simp at at'
  · intro l a at'
    obtain ⟨d,decl,lt,rfl⟩ := starting ok at'
    obtain ⟨v,at',eq,has,live⟩ := fits l d decl lt
    rw [term l d decl lt]
    refine ⟨d,v,decl,?_,(value l d decl lt).1,by rw [eq]; exact imageSees has⟩
    rw [first,List.getElem?_append_left (by rw [good.count]; exact lt)]
    exact at'
  · intro l a c ty at' _ _
    obtain ⟨d,decl,lt,rfl⟩ := starting ok at'
    rw [term l d decl lt]
  · intro l a at'
    obtain ⟨d,decl,lt,rfl⟩ := starting ok (l := l) (a := a) (by rw [at']; rfl)
    exact term l d decl lt

/-- Every run from admissible arguments, in either logic. -/
theorem runs {Q : Store → Value → Prop} (L : Logic p f Q) {code : Block} (made : goals p f = some gs) (body : f.body = some code)
    (valid : ∀ g ∈ gs, L.tot = true ∨ g.cls ≠ .termination → g.Valid p) (finite : L.tot = true → f.mayDiverge = false)
    (good : Suits p f args) (pre : Requires p f args) (post : ∀ t v, Promises p f args t v → Q t v)
    (falls : ∀ vs, Less (size p f (inputs vs)) (size p f (inputs args)) → L.low vs) (within : ∀ i ∈ calleesIn code, L.may i)
    (shape : typed p f s = true) (first : s.locals = args ++ List.replicate (f.locals.length - args.length) empty) :
    L.Go n [.block (machine.start code)] s := by
  obtain ⟨all,made',rfl⟩ := Option.map_eq_some_iff.mp made
  simp only [walk,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at made'
  obtain ⟨_,_,_,⟨_,_⟩,code',body',one,_,σ,begin',⟨_,pre'⟩,supp,o,made,_,ended,_,closed,rfl⟩ := made'
  rw [body] at body'; cases body'
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,List.isEmpty_iff] at ended
  obtain ⟨h,past⟩ := starts' begin' good pre.1 shape first
  have pasts : ∀ ρ, Agree f.params.length (seed p args) ρ → Past p σ.cur (inputs args) ρ := by
    intro ρ same l a at'
    obtain ⟨d,decl,lt,rfl⟩ := starting begin' (l := l) (a := a) (by rw [at']; rfl)
    rw [← past l _ at']
    exact (Term.sameVal (by simp [Term.low,lt]) same).symm
  have sound : Sound p L.tot o.goals := by
    intro g inside kind
    have member : g ∈ one ++ o.goals := List.mem_append_right _ inside
    exact Obligation.good (List.all_eq_true.mp closed g member) (valid g ((List.mergeSort_perm _ _).mem_iff.mpr member) kind)
  obtain ⟨facts,same⟩ := supposed (ρ := seed p args) supp h.facts fun c inside t shown => by
    have right := renders c.prop (v := ⟨inputs args,inputs args,.unit,fun _ => .unit⟩)
      ⟨fun l t => past l t,fun l t => past l t,fun t eq => by simp [Sym.env] at eq,fun i t eq => by simp [Sym.env] at eq⟩ shown
    simp only [Right,if_true] at right
    exact right.mpr (pre.2 c inside)
  refine every finite post falls code within _ _ pre' o f.params.length (seed p args) made sound ⟨Nat.le_refl _,pasts⟩ _ (machine.init code) n s []
    ⟨_,.refl,h.fine,facts,by rw [same]; exact h.sim,shape,by rw [same]; exact h.long⟩ fun n' _ => ⟨fun τ eq => ?_,fun x inside => ?_⟩
  · rw [ended.1] at eq; contradiction
  · rw [ended.2] at inside; contradiction

/-! The theorems. -/

/-- The initial store. -/
def loaded (f : Func) (args : List Value) : Store :=
  ⟨args ++ List.replicate (f.locals.length - args.length) empty,[],[]⟩

/-- Every parameter of an accepted function is a value. -/
theorem valuesOf (ok : Static.function p f = true) : ∀ q ∈ f.params, q.mode ≠ .RefMut := by
  simp only [Static.function,Bool.and_eq_true] at ok
  intro q inside
  obtain ⟨i,at'⟩ := List.mem_iff_getElem?.mp inside
  have := List.all_eq_true.mp ok.1.1.1.1.2 (q,i) (List.mem_zipIdx_iff_getElem?.mpr at')
  simp only [Bool.and_eq_true,decide_eq_true_eq] at this
  rw [this.2]; simp

/-- Without exclusive parameters a postcondition only names the values of the
    arguments and the result. -/
theorem finalsPlain {ini : Nat → Image} (plain : ∀ q ∈ f.params, q.mode ≠ .RefMut) : finals f ini t = ini := by
  funext l
  have : exclusive f l = false := by
    cases eq : exclusive f l with
    | false => rfl
    | true =>
      obtain ⟨q,at',mode⟩ := (Option.any_eq_true ..).mp eq
      exact absurd (of_decide_eq_true mode) (plain q (List.mem_of_getElem? at'))
  simp [finals,this]

theorem opens' {code : Block} (ok : Static.accepts p = true) (index : p.fns[fid]? = some f) (body : f.body = some code)
    (good : Static.Admissible p f args) (depth : 0 < b.depth) :
    Begins p fid args b f ⟨Raw.start machine fid code,[],0⟩ (loaded f args) ∧ (Static.Closed p f ∧ ∀ q ∈ f.params, q.mode ≠ .RefMut) ∧
      Static.Inv p f ⟨Raw.start machine fid code,[],0⟩ (loaded f args) ∧ typed p f (loaded f args) = true := by
  have first : beginAt machine p fid = some ⟨Raw.start machine fid code,[],0⟩ := by simp [beginAt,index,body]
  have fine := Static.ofAccepts ok index first
  obtain ⟨c,s,begins,_⟩ := Static.begun fine index body good depth
  have eq := begins.2.2.1
  rw [first] at eq; cases eq
  have start' := begins.2.2.2.2
  obtain ⟨_,_,shape,_⟩ := initialized start'
  rw [Static.ready fine good] at start'; cases start'
  exact ⟨begins,⟨Static.closedOf fine,valuesOf fine⟩,Static.entered fine begins,shape⟩

/-- Safety. If every obligation except those of termination is valid, a call
    returns a value that satisfies the postconditions, or runs out of its
    depth, its steps or its evaluation fuel. -/
theorem safe {code : Block} (ok : Static.accepts p = true) (index : p.fns[fid]? = some f) (body : f.body = some code)
    (made : goals p f = some gs) (valid : ∀ g ∈ gs, g.cls ≠ .termination → g.Valid p)
    (good : Static.Admissible p f args) (pre : Requires p f args) :
    Clean (Promises p f args) (enter p fid args b n) := by
  rcases Nat.eq_zero_or_pos b.depth with zero | depth
  · simp [enter,zero,Clean]
  · obtain ⟨begins,closed,inv,shape⟩ := opens' ok index body good depth
    rw [starts begins]
    exact runs (partly closed.1 closed.2 (Promises p f args) b) made body (fun g m kind => valid g m (by simpa [partly] using kind))
      (by simp [partly]) (suits good) pre (fun _ _ h => h)
      (fun _ _ => trivial) (fun _ _ => trivial) shape rfl _ rfl inv

/-- A fault at a reached store is the outcome of the run with enough fuel. -/
theorem follows (path : Live machine engine p f b k c s z t) (bad : Fails machine engine p f b z t why) :
    ∃ i ticks, drive machine engine p f b (k+1) c s = .rejected why i ticks := by
  induction path with
  | here c s =>
    rw [drive]
    simp only [Fails] at bad
    dsimp only
    split <;> rename_i room
    · rw [if_pos room] at bad; exact ⟨_,_,by rw [bad]⟩
    · rw [if_neg room] at bad
      split at bad <;> rename_i eq
      · rw [eq]; exact ⟨_,_,by rw [bad]⟩
      · rw [eq]
        dsimp only
        split at bad <;> rename_i shape
        · rw [if_pos shape]
          split at bad <;> rename_i status result
          · contradiction
          · rw [status,result]; dsimp only; rw [if_neg (by simp [bad.1])]; exact ⟨_,_,by rw [bad.2]⟩
          · split
            · rename_i one two; exact (status one two).elim
            · rename_i v one two; exact (result v one two).elim
            · exact ⟨_,_,by rw [bad]⟩
        · rw [if_neg shape]; exact ⟨_,_,by rw [bad]⟩
  | @more m c z s t d go later ih =>
    obtain ⟨i,ticks,eq⟩ := ih bad
    have room : spent machine b c = false := unspent (.inl go.2.2.1)
    rw [drive]
    simp only [room,go.1,go.2.1,go.2.2.1,go.2.2.2,eq,Bool.false_eq_true,if_false,if_true]
    exact ⟨_,_,rfl⟩

/-- No store that a run reaches stops with a fault. -/
theorem faultless {code : Block} (ok : Static.accepts p = true) (index : p.fns[fid]? = some f) (body : f.body = some code)
    (made : goals p f = some gs) (valid : ∀ g ∈ gs, g.cls ≠ .termination → g.Valid p)
    (good : Static.Admissible p f args) (pre : Requires p f args) (begins : Begins p fid args b f c s)
    (path : Live machine engine p f b k c s z t) (bad : Fails machine engine p f b z t why) :
    why = .limit ∧ spent machine b z = true := by
  obtain ⟨i,ticks,eq⟩ := follows path bad
  have all := safe (b := b) (n := k+1) ok index body made valid good pre
  rw [starts begins,eq] at all
  have all : why = .limit := all
  subst all
  rcases Static.neverInvalid ok begins path bad with h | h
  · exact h
  · simp at h

/-- The first theorem from package bytes. -/
theorem fromBytes {code : Block} (read : decode bytes = some p) (ok : Static.accepts p = true) (index : p.fns[fid]? = some f)
    (body : f.body = some code) (made : goals p f = some gs) (valid : ∀ g ∈ gs, g.cls ≠ .termination → g.Valid p)
    (good : Static.Admissible p f args) (pre : Requires p f args) :
    (∃ out, entry bytes fid args b n = .success out ∧ Promises p f args out.memory out.value ∧ Ensures p fid args b n out) ∨
      ∃ i ticks, entry bytes fid args b n = .rejected .limit i ticks := by
  have same : entry bytes fid args b n = enter p fid args b n := by simp [entry,read]
  have all := safe (b := b) (n := n) ok index body made valid good pre
  cases result : enter p fid args b n with
  | rejected why i ticks =>
    rw [result] at all
    have all : why = .limit := all
    subst all
    exact .inr ⟨i,ticks,by rw [same,result]⟩
  | success out =>
    rw [result] at all
    have done : entry bytes fid args b n = .success out := by rw [same,result]
    obtain ⟨q,only,more⟩ := sound done
    have eq : q = p := (unique read q).mp ((only q).mpr rfl)
    subst eq
    exact .inl ⟨out,done,all,more⟩

/-- Total correctness. If every obligation is valid, there is a number of
    steps from which each run with evaluation fuel above its rank returns. -/
theorem total {code : Block} (read : decode bytes = some p) (ok : Static.accepts p = true) (index : p.fns[fid]? = some f)
    (body : f.body = some code) (made : goals p f = some gs) (valid : ∀ g ∈ gs, g.Valid p) (finite : f.mayDiverge = false)
    (good : Static.Admissible p f args) (pre : Requires p f args) :
    ∃ steps, ∀ b : Budget, 0 < b.depth → steps ≤ b.steps → ∀ n, rank b (⟨Raw.start machine fid code,[],0⟩ : Config Window) < n →
      ∃ out, entry bytes fid args b n = .success out ∧ Promises p f args out.memory out.value ∧ Ensures p fid args b n out := by
  obtain ⟨_,closed,inv,shape⟩ := opens' (b := ⟨0,1⟩) ok index body good (by simp)
  obtain ⟨m,halts⟩ := runs (n := 0) (wholly closed.1 closed.2 (Promises p f args)) made body (fun g m _ => valid g m) (fun _ => finite) (suits good)
    pre (fun _ _ h => h)
      (fun _ _ => trivial) (fun _ _ => trivial) shape rfl ⟨Raw.start machine fid code,[],0⟩ rfl inv
  refine ⟨m,fun b depth enough n fuel => ?_⟩
  obtain ⟨begins,_⟩ := opens' (b := b) ok index body good depth
  obtain ⟨out,done,post⟩ := halts b (by simpa using enough) n fuel
  have ran : entry bytes fid args b n = .success out := by
    simp only [entry,read]; rw [starts begins,done]
  obtain ⟨q,only,more⟩ := sound ran
  have eq : q = p := (unique read q).mp ((only q).mpr rfl)
  subst eq
  exact ⟨out,ran,post,more⟩

#print axioms safe
#print axioms faultless
#print axioms fromBytes
#print axioms total
end Makoto.S1.Raw.Full.Goal
