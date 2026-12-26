import DataCallNative

/-! What the checker says about one activation. A callee starts in the state
    of its signature, whatever its caller does. A checked `Return` yields a
    value of the result type, and each exclusive parameter yields a complete
    value of the parameter type. -/
namespace Makoto.S1.Raw.Full.Calls
open Schema Static
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

variable {p : Program} {f g : Func} {r : Rule} {st u e : St} {s t w : Store} {l k n : Nat} {d : LocalDecl}
variable {v x : Value} {vs : List Value} {q : Place} {ty : Ty} {o : Operand} {m : ParamMode} {qs : List Param}

/-! Parameters by mode. -/

theorem paramsNodup : (params m n qs).Nodup := by
  induction qs generalizing n with
  | nil => simp [params]
  | cons q qs ih =>
    rw [params]
    split
    · refine List.nodup_cons.mpr ⟨fun h => ?_,ih⟩
      obtain ⟨i,_,_,_,eq⟩ := paramsMem.mp h
      omega
    · exact ih

theorem modeMem : l ∈ params m 0 f.params ↔ modeOf f l = some m := by
  rw [paramsMem]
  simp only [modeOf,Option.map_eq_some_iff,Nat.zero_add]
  constructor
  · rintro ⟨i,q,at',mode,rfl⟩; exact ⟨q,at',mode⟩
  · rintro ⟨q,at',mode⟩; exact ⟨l,q,at',mode,rfl⟩

/-! Statements inside one activation. -/

theorem atomicElse {k : StmtKind} (one : ∀ q o, k ≠ .Assign q o)
    (two : ∀ dst i args ghosts, k ≠ .Call dst (.Fn i) args ghosts) : atomic r p f st k = Static.atomic p f st k := by
  cases k
  case Assign => exact absurd rfl (one _ _)
  case Call dst callee args ghosts => cases callee; exact absurd rfl (two _ _ _ _)
  all_goals rfl

theorem inner {k : StmtKind} (m : Models p f st s) (ok : atomic r p f st k = some u)
    (other : ∀ dst i args ghosts, k ≠ .Call dst (.Fn i) args ghosts) : Safe (inside f s k) (After p f u) := by
  cases k
  case Call dst callee args ghosts => cases callee; exact absurd rfl (other _ _ _ _)
  case Assign q o =>
    simp only [atomic,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Prod.exists] at ok
    obtain ⟨_,open',t,w,first,ok⟩ := ok
    obtain ⟨v,r,read,good,m⟩ := operandOk m first
    refine granted open' ?_
    refine Safe.bind (needed read (P := (· = (v,r))) rfl) ?_
    rintro _ rfl
    split at ok
    · rename_i root
      obtain ⟨t',_,stored,_,m⟩ := entered' m ok good
      have eq : q = ⟨q.localId,[]⟩ := by cases q; simp_all
      rw [← eq] at stored
      exact Safe.bind (needed stored (P := (· = t')) rfl) (by rintro _ rfl; exact ⟨rfl,rfl,m⟩)
    · simp only [Option.bind_eq_some_iff,guarded] at ok
      obtain ⟨_,⟨safe,types,free⟩,fill⟩ := ok
      obtain ⟨v0,d',pi,x,at',decl',go,found,typed,old,back⟩ := located m types safe
      obtain ⟨w',write⟩ := writes (new := v) (reads go)
      obtain ⟨t',store⟩ := stores (slotLt at') w'
      have none : x.owners = [] := by
        rcases free with gone | plain
        · exact m.clean q v0 pi x (by simpa using gone) at' go
        · exact freeOwners plain old
      have done := writeModels m (filled' fill (hasLive good) fun plain => freeOwners plain good) at'
        (nodeChange go (locatedSingle found) write) store decl' (back v w' (widen good) write)
      have stored : assign r q v = some t' := by
        simp [assign,found,hasLive good,none,guard,write,store]
      exact Safe.bind (needed stored (P := (· = t')) rfl) (by rintro _ rfl; exact ⟨rfl,rfl,done⟩)
  all_goals
    rw [atomicElse (by simp) other] at ok
    rw [insideElse (by simp)]
    exact atomicOk m ok

/-! A slice in a slot keeps its number of elements. -/

/-- `L` gives the numbers of elements of the slices of one activation. -/
def Sized (p : Program) (g : Func) (L : Nat → Nat) (s : Store) : Prop := ∀ (l : Nat) d v,
  g.locals[l]? = some d → sliced p d.ty = true → s.locals[l]? = some v → v.kind = .hole ∨ v.children.length = L l

/-- No slot of a slice receives another number of elements. -/
def Fixed (p : Program) (g : Func) (s t : Store) : Prop := ∀ (l : Nat) d,
  g.locals[l]? = some d → sliced p d.ty = true → Stays l s t

variable {L : Nat → Nat} {code : StmtKind}

theorem Sized.fixed (long : Sized p g L s) (same : Fixed p g s t) : Sized p g L t := fun l d v decl slice at' => by
  rcases same l d decl slice v at' with gap | ⟨x,old,kind,len⟩
  · exact .inl gap
  · exact (long l d x decl slice old).imp (kind ▸ ·) (len ▸ ·)

theorem boundFlat (ok : bind p f st l ty = some u) (decl : f.locals[l]? = some d) : sliced p d.ty = false := by
  simp only [Static.bind,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded] at ok
  obtain ⟨_,decl',_,⟨rfl,_,flat⟩,_⟩ := ok
  rw [decl] at decl'; cases decl'
  simpa using flat

theorem bindersFlat {moved : Bool} {bs : List (Option Nat × Ty)} (ok : binders p f moved st bs = some u)
    (inside : l ∈ bs.filterMap (·.1)) (decl : f.locals[l]? = some d) : sliced p d.ty = false := by
  induction bs generalizing st with
  | nil => simp at inside
  | cons b bs ih =>
    obtain ⟨b,t⟩ := b
    cases b with
    | none =>
      simp only [binders,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,ok⟩ := ok
      exact ih ok (by simpa using inside)
    | some k =>
      simp only [binders,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨_,one,rest⟩ := ok
      simp only [List.filterMap_cons,List.mem_cons] at inside
      rcases inside with rfl | inside
      · exact boundFlat one decl
      · exact ih rest inside

theorem arrivedFlat {moved : Bool} {pat : Pattern} (ok : arrive p f moved ty st pat = some u) (inside : l ∈ named pat)
    (decl : f.locals[l]? = some d) : sliced p d.ty = false := by
  cases pat <;> simp only [named,List.not_mem_nil] at inside
  case Some b =>
    simp only [arrive,Option.bind_eq_bind] at ok
    split at ok <;> try contradiction
    simp only [Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,ok⟩ := ok
    refine bindersFlat ok ?_ decl
    cases b <;> simp_all
  case Bind k bs =>
    simp only [arrive,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded] at ok
    obtain ⟨ts,_,_,len,ok⟩ := ok
    refine bindersFlat ok ?_ decl
    obtain ⟨b,member,eq⟩ := List.mem_filterMap.mp inside
    obtain ⟨i,at'⟩ := List.mem_iff_getElem?.mp member
    have lt : i < ts.length := by rw [← len]; exact (List.getElem?_eq_some_iff.mp at').choose
    exact List.mem_filterMap.mpr ⟨(b,ts[i]),List.mem_iff_getElem?.mpr ⟨i,by
      rw [List.getElem?_zip_eq_some]; exact ⟨at',List.getElem?_eq_getElem lt⟩⟩,eq⟩

theorem armsFlat {moved : Bool} {as : List SwitchArm} {all : List Out} (ok : arms r p f as moved ty st = some all)
    (inside : l ∈ as.flatMap fun a => named a.pattern) (decl : f.locals[l]? = some d) : sliced p d.ty = false := by
  induction as generalizing all with
  | nil => simp at inside
  | cons a as ih =>
    simp only [arms,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,one,_,rest,_⟩ := ok
    simp only [List.flatMap_cons,List.mem_append] at inside
    rcases inside with inside | inside
    · obtain ⟨pat,body⟩ := a
      simp only [arm,Option.bind_eq_bind,Option.bind_eq_some_iff] at one
      obtain ⟨_,start,_⟩ := one
      exact arrivedFlat start inside decl
    · exact ih rest inside

theorem delivered {args : List Arg} (ok : deliver p f st (some l) ty args = some u) :
    ∃ d, f.locals[l]? = some d ∧ bind p f st l ty = some u := by
  simp only [deliver,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨d,decl,ok⟩ := ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,bound⟩ := ok
  exact ⟨d,decl,bound⟩

/-- A checked statement stores no whole slice. -/
theorem wholeFlat {o : Out} (ok : action r p f code st = some o) (inside : l ∈ whole code)
    (decl : f.locals[l]? = some d) : sliced p d.ty = false := by
  cases code <;> simp only [whole,List.not_mem_nil] at inside
  case Switch c as =>
    simp only [action,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
    obtain ⟨_,_,_,_,_,_,every,_⟩ := ok
    exact armsFlat every inside decl
  all_goals
    simp only [action,Option.map_eq_some_iff,atomic,Static.atomic,Option.bind_eq_bind,Option.bind_eq_some_iff,
      guarded,Prod.exists] at ok
  case Let =>
    obtain ⟨_,⟨_,_,_,_,bound⟩,_⟩ := ok
    simp only [List.mem_singleton] at inside; subst inside
    exact boundFlat bound decl
  case Assign q o =>
    obtain ⟨_,⟨_,_,_,_,_,ok⟩,_⟩ := ok
    split at inside <;> try contradiction
    rename_i root
    simp only [root,if_true] at ok
    simp only [List.mem_singleton] at inside; subst inside
    exact boundFlat ok decl
  case BoundsCheck =>
    obtain ⟨_,⟨_,_,_,_,_,_,_,_,_,_,_,bound,_⟩,_⟩ := ok
    simp only [List.mem_singleton] at inside; subst inside
    exact boundFlat bound decl
  case RangeCheck =>
    obtain ⟨_,⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,one,_,two,_⟩,_⟩ := ok
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl | rfl
    · exact boundFlat one decl
    · exact boundFlat two decl
  case Call dst callee args ghosts =>
    cases callee
    simp only [Option.mem_toList] at inside
    subst inside
    have no : ∀ i, printSite p (some l) i args ghosts = none := by
      intro i
      simp only [printSite]
      cases p.fns[i]? <;> simp [output]
    simp only [no] at ok
    split at ok
    · split at ok
      rotate_left
      · simp at ok
      obtain ⟨_,ok,_⟩ := ok
      obtain ⟨_,_,bound⟩ := delivered ok
      exact boundFlat bound decl
    simp only [callee,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,⟨_,_,_,_,_,_,ok⟩,_⟩ := ok
    obtain ⟨_,_,bound⟩ := delivered ok
    exact boundFlat bound decl

theorem insideFixed {c : Full.Change} {o : Out} (ok : action r p f code st = some o) (ran : inside f s code = .ok c) :
    Fixed p f s c.data := fun l d decl slice => insideStays (fun here => by
  rw [wholeFlat ok here decl] at slice; contradiction) ran

/-! Entering a function. -/

theorem functionParts (ok : function r p f = true) : f.params.length ≤ f.locals.length ∧ Closed p f ∧
    signature f = true ∧ ∃ code, f.body = some code ∧ block r p f code (begin f) = some ⟨none,[]⟩ := by
  simp only [function,Bool.and_eq_true] at ok
  obtain ⟨decl,last⟩ := ok
  obtain ⟨enough,ty,frame⟩ := declaredParts decl
  split at last <;> try contradiction
  rename_i code body
  split at last <;> try contradiction
  rename_i eq
  exact ⟨enough,ty,by simp [signature,body,frame],code,body,eq⟩

/-- Complete arguments of the parameter types, in a store where every other
    slot is empty. -/
theorem freshModels (enough : g.params.length ≤ g.locals.length) (count : vs.length = g.params.length)
    (typed : ∀ (i : Nat) v d, vs[i]? = some v → g.locals[i]? = some d → Has p false d.ty v) :
    Models p g (begin g) ⟨vs ++ List.replicate (g.locals.length - vs.length) empty,[],[]⟩ := by
  have flag : ∀ l, ((List.replicate g.params.length true ++
      List.replicate (g.locals.length - g.params.length) false)[l]?).getD false = true → l < vs.length := by
    intro l yes
    rw [List.getElem?_append] at yes
    split at yes
    · rename_i near; simpa [count] using near
    · rw [List.getElem?_replicate] at yes; split at yes <;> simp at yes
  constructor
  · simp; omega
  · intro l v d at' decl
    rcases padded at' with here | ⟨_,rfl⟩
    · exact widen (typed l v d here decl)
    · exact .gap rfl
  · intro l v pi x whole at' found hole
    have near := flag l whole
    rcases padded at' with here | ⟨far,_⟩
    · obtain ⟨d,decl⟩ : ∃ d, g.locals[l]? = some d := ⟨_,List.getElem?_eq_getElem (by omega)⟩
      exact absurd hole (liveGet (hasLive (typed l v d here decl)) found)
    · omega
  · intro l v may at'
    rcases padded at' with here | ⟨_,rfl⟩
    · have near : l < g.params.length := by rw [← count]; exact (List.getElem?_eq_some_iff.mp here).choose
      simp [St.may,begin,List.getElem?_append,near] at may
    · exact noHole
  all_goals simp [begin]

/-! Leaving a function. -/

/-- The final values are complete and of the types of their parameters. A
    slice has as many elements as at the call. -/
def Returns (p : Program) (g : Func) (L : Nat → Nat) (back : Targets) (outs : List (Option Place × Value)) : Prop :=
  outs.map (·.1) = back.map (·.2) ∧
  ∀ (j : Nat) k q x d, back[j]? = some (k,q) → outs[j]? = some (q,x) → g.locals[k]? = some d →
    Has p false d.ty x ∧ (sliced p d.ty = true → x.children.length = L k)

/-- What `collect` needs: exclusive parameters are complete, and nothing but
    those and the shared ones still owns a box. -/
structure Ready (p : Program) (g : Func) (L : Nat → Nat) (back : Targets) (t : Store) : Prop where
  size : t.locals.length = g.locals.length
  whole : ∀ k q, (k,q) ∈ back → k ∉ viewsOf g ∧ ∃ v d, t.locals[k]? = some v ∧ g.locals[k]? = some d ∧
    Has p false d.ty v ∧ (sliced p d.ty = true → v.children.length = L k)
  keys : (back.map (·.1)).Nodup
  clear : ∀ l v, l ∉ viewsOf g → l ∉ back.map (·.1) → t.locals[l]? = some v → v.owners = []

theorem takeRoot (at' : s.locals[l]? = some v) (live : v.live = true) :
    ∃ t, take s ⟨l,[]⟩ false = some (v,t) ∧ s.replace l empty = some t := by
  obtain ⟨t,store⟩ := stores (slotLt at') empty
  exact ⟨t,by simp [take,partly,cut,locate,at',resolve,get,live,guard,patch,store],store⟩

theorem seenNone {views : List Nat} {xs : List Value} {n : Nat}
    (none : ∀ (i : Nat) v, xs[i]? = some v → n+i ∉ views → v.owners = []) : seen views n xs = [] := by
  refine List.flatMap_eq_nil_iff.mpr fun ⟨v,i⟩ inside => ?_
  obtain ⟨le,at'⟩ := List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mp inside
  show (if views.contains i then [] else v.owners) = []
  split
  · rfl
  · rename_i far
    exact none (i-n) v at' (by rw [show n+(i-n) = i by omega]; simpa using far)

theorem collects {back : Targets} (ready : Ready p g L back t) :
    ∃ outs w, collect (viewsOf g) back t = some (outs,w) ∧ Returns p g L back outs ∧ seen (viewsOf g) 0 w.locals = [] := by
  induction back generalizing t with
  | nil =>
    refine ⟨[],t,rfl,⟨rfl,by simp⟩,seenNone fun i v at' far => ready.clear i v (by simpa using far) (by simp) at'⟩
  | cons b back ih =>
    obtain ⟨k,q⟩ := b
    obtain ⟨far,v,d,at',decl,good,long⟩ := ready.whole k q (by simp)
    obtain ⟨t',got,store⟩ := takeRoot at' (hasLive good)
    have keys := ready.keys
    simp only [List.map_cons,List.nodup_cons] at keys
    obtain ⟨outs,w,rest,⟨places,types⟩,none⟩ := ih (t := t') {
      size := by obtain ⟨_,rfl⟩ := replaced store; simpa using ready.size
      whole := fun k' q' here => by
        obtain ⟨far,v,d,old,decl,good⟩ := ready.whole k' q' (by simp [here])
        have ne : k' ≠ k := fun eq => keys.1 (eq ▸ List.mem_map.mpr ⟨_,here,rfl⟩)
        exact ⟨far,v,d,by rw [slotNe store ne]; exact old,decl,good⟩
      keys := keys.2
      clear := fun l v out out' new => by
        by_cases same : l = k
        · subst same
          rw [slotEq store] at new; cases new; exact noHole
        · rw [slotNe store same] at new
          exact ready.clear l v out (by simp [same,out']) new }
    refine ⟨(q,v)::outs,w,?_,⟨by simp [places],?_⟩,none⟩
    · simp [collect,far,guard,got,rest]
    · intro j k' q' x d' here there decl'
      cases j with
      | zero =>
        simp at here there
        obtain ⟨rfl,rfl⟩ := here
        obtain ⟨_,rfl⟩ := there
        rw [decl] at decl'; cases decl'; exact ⟨good,long⟩
      | succ j => exact types j k' q' x d' (by simpa using here) (by simpa using there) decl'

theorem leaves {back : Targets} (enough : g.params.length ≤ g.locals.length) (m : Models p g e t)
    (long : Sized p g L t) (ok : leave p g e = true) (keys : back.map (·.1) = mutsOf g) : Ready p g L back t := by
  have rule : ∀ l d, g.locals[l]? = some d → (match modeOf g l with
      | some .Ref => true
      | some .RefMut => e.ready ⟨l,[]⟩
      | _ => !e.may l || plain p d.ty) = true := by
    intro l d decl
    exact List.all_eq_true.mp ok (d,l) (List.mk_mem_zipIdx_iff_getElem?.mpr decl)
  refine ⟨m.size,fun k q here => ?_,by rw [keys]; exact paramsNodup,fun l v far far' at' => ?_⟩
  · have mode : modeOf g k = some .RefMut := modeMem.mp (by
      have : k ∈ back.map (·.1) := List.mem_map.mpr ⟨_,here,rfl⟩
      rwa [keys] at this)
    have low : k < g.locals.length := by
      simp only [modeOf,Option.map_eq_some_iff] at mode
      obtain ⟨_,at',_⟩ := mode
      have := (List.getElem?_eq_some_iff.mp at').choose
      omega
    have decl := List.getElem?_eq_getElem low
    have safe := rule k _ decl
    simp only [mode] at safe
    obtain ⟨v,at',_,good⟩ := fromRoot m decl safe
    exact ⟨fun h => (by have := modeMem.mp h; rw [mode] at this; cases this),v,_,at',decl,good,fun slice =>
      (long k _ v decl slice at').resolve_left (liveGet (hasLive good) (pi := []) rfl)⟩
  · have low : l < g.locals.length := by rw [← m.size]; exact slotLt at'
    have decl := List.getElem?_eq_getElem low
    have safe := rule l _ decl
    rw [keys] at far'
    split at safe
    · rename_i mode; exact absurd (modeMem.mpr mode) far
    · rename_i mode; exact absurd (modeMem.mpr mode) far'
    · simp only [Bool.or_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true] at safe
      exact safe.elim (m.none l v · at') fun plain => freeOwners plain (m.typed l v _ at' decl)

/-! Calls. -/

/-- The numbers of elements of the arguments. -/
def sizes (vs : List Value) (k : Nat) : Nat := ((vs[k]?).map (·.children.length)).getD 0

theorem sizedOwn : Sized p g (sizes s.locals) s := fun _ _ _ _ _ at' => .inr (by simp [sizes,at'])

/-- The caller accepts any outcome of its callee that fits the signature. -/
def Waits (p : Program) (f g : Func) (L : Nat → Nat) (up : Act) (back : Targets) (dst : Option Nat) (st : St) : Prop :=
  ∀ outs v, Returns p g L back outs → Has p false g.ret v →
    ∃ w, resume up dst outs v = some w ∧ Models p f st w ∧ Fixed p f up.store w

/-- What an operation requires of the values that its arguments give it. -/
def Asks (p : Program) (g : Func) (s : Store) (args : List Arg) : Prop := ∀ op vs looks back t,
  opOf g = some op → lend p (elems p g) s 0 g.params args = some (vs,looks,back,t) → permits op vs = true

/-- What a rule for arguments has to show. `needs` is an obligation on the
    store before the call which the checker leaves to a proof. It covers what
    an operation requires. -/
structure Lends (r : Rule) (needs : Program → Func → Func → Store → List Arg → Prop) : Prop where
  asks : ∀ {p : Program} {f g : Func} {st u : St} {s : Store} {args : List Arg}, native p g = true →
    r p f st g args = some u → needs p f g s args → Asks p g s args
  ok : ∀ {p : Program} {f g : Func} {st u : St} {s : Store} {args : List Arg}, Closed p f → Closed p g →
    Models p f st s → framed g = true → r p f st g args = some u →
    (∀ l ∈ args.flatMap claimed, l ∉ viewsOf f) → needs p f g s args →
    ∃ vs looks back t, lend p (elems p g) s 0 g.params args = some (vs,looks,back,t) ∧ steady (elems p g) t vs looks = true ∧
      looks.map (·.1) = viewsOf g ∧ back.map (·.1) = mutsOf g ∧
      (∀ (i : Nat) v d, vs[i]? = some v → g.locals[i]? = some d → Has p false d.ty v) ∧
      typed p f t = true ∧
      ∀ outs, Returns p g (sizes vs) back outs →
        ∃ w, restore (viewsOf f) outs t = some w ∧ Models p f u w ∧ Fixed p f t w

theorem lendLength {e : Nat → Bool} {looks : Loans} {back : Targets} {args : List Arg} {t : Store} (ok : lend p e s k qs args = some (vs,looks,back,t)) :
    vs.length = qs.length := by
  induction qs generalizing s k args vs looks back t with
  | nil => cases args <;> simp only [lend,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at ok; rw [← ok.1]; rfl
  | cons q qs ih =>
    cases args with
    | nil => simp [lend] at ok
    | cons a args =>
      simp only [lend,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
        Prod.mk.injEq,Prod.exists] at ok
      obtain ⟨_,_,_,_,_,_,_,_,_,rest,rfl,_⟩ := ok
      simp [ih rest]

/-- An activation of a function with the loans of its signature. -/
structure Stands (p : Program) (f : Func) (a : Act) : Prop where
  fn : p.fns[a.fid]? = some f
  views : a.views = viewsOf f
  back : a.back.map (·.1) = mutsOf f

variable {needs : Program → Func → Func → Store → List Arg → Prop}

/-- The checked rest of a call: the loans come back, then the result. -/
theorem delivers {L : Nat → Nat} {z : St} {up : Act} {back : Targets} {dst : Option Nat} {args : List Arg}
    (views : up.views = viewsOf f) (clear : ∀ l, dst = some l → l ∉ viewsOf f)
    (home : ∀ outs, Returns p g L back outs →
      ∃ w, restore (viewsOf f) outs up.store = some w ∧ Models p f z w ∧ Fixed p f up.store w)
    (ok : deliver p f z dst g.ret args = some u) : Waits p f g L up back dst u := by
  intro outs v fine value
  obtain ⟨w,stored,models,fixed⟩ := home outs fine
  simp only [resume,views,stored,Option.bind_eq_bind,Option.bind_some]
  cases dst with
  | none =>
    simp only [deliver,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,unit',rfl⟩ := ok
    rw [unit'] at value
    cases value with
    | gap no => cases no
    | unit => exact ⟨w,by simp [result,guard],models,fixed⟩
  | some l =>
    obtain ⟨d,decl,bound⟩ := delivered ok
    obtain ⟨w',_,stored,_,models⟩ := entered' models bound value
    refine ⟨w',by simp [result,clear l rfl,guard,stored],models,fun l' d' decl' slice =>
      (fixed l' d' decl' slice).trans (assignSame (q := ⟨l,[]⟩) (fun eq => ?_) stored).stays⟩
    dsimp only at eq
    subst eq
    rw [boundFlat bound decl'] at slice; contradiction

theorem framedOf (sig : signature g = true) : framed g = true := by
  simp only [signature,Bool.and_eq_true] at sig; exact sig.2

theorem byteTyped (p : Program) (b : Option UInt8) : Has p false byteType (byteValue b) := by
  cases b with
  | none => exact .none
  | some x =>
    refine .some (.number ?_)
    have bound := x.toNat_lt
    simp [Data.inRange,Data.bits,Data.signed]
    omega

theorem quietArgs {dst : Option Nat} {i : Nat} {args : List Arg} {ghosts : List Spec}
    (quiet : gentle f (.Call dst (.Fn i) args ghosts) = true) :
    (∀ l, dst = some l → l ∉ viewsOf f) ∧ ∀ l ∈ args.flatMap claimed, l ∉ viewsOf f := by
  simp only [gentle,Bool.and_eq_true] at quiet
  have clear : ∀ l ∈ touched (.Call dst (.Fn i) args ghosts), l ∉ viewsOf f := fun l hit => by
    simpa using List.all_eq_true.mp quiet.1 l hit
  exact ⟨fun l eq => clear l (by simp [touched,eq]),fun l hit => clear l (by simp only [touched,List.mem_append]; exact .inr hit)⟩

/-- A read installs exactly the next response without disturbing loaned
    places. No premise on that response is needed. -/
theorem readChecked {m : State} (here : Stands p f m.live) (models : Models p f st m.live.store)
    {i l : Nat} (quiet : gentle f (.Call (some l) (.Fn i) [] []) = true)
    (del : deliver p f st (some l) byteType [] = some u) :
    ∃ t, receive m (some l) = .ok {data := {m with live := {m.live with store := t}, input := nextInput m.input}} ∧
      m.live.store.replace l (byteValue (m.input 0)) = some t ∧ Models p f u t ∧ Fixed p f m.live.store t := by
  obtain ⟨d,decl,bound⟩ := delivered del
  obtain ⟨t,put,stored,_,model⟩ := entered' models bound (byteTyped p (m.input 0))
  have clear : l ∉ m.live.views := by rw [here.views]; exact (quietArgs quiet).1 l rfl
  have sent : result m.live.views m.live.store (byteValue (m.input 0)) (some l) = some t := by
    simp [result,clear,guard,stored]
  refine ⟨t,?_,put,model,?_⟩
  · simp only [receive,sent,must,Bind.bind,Except.bind]; rfl
  · intro l' d' decl' slice
    exact (assignSame (q := ⟨l,[]⟩) (fun eq => by
      dsimp only at eq; subst eq; rw [boundFlat bound decl'] at slice; contradiction) stored).stays

/-- A checked operation whose precondition holds runs, and the caller is in
    the state after the call. -/
theorem serves {m : State} {dst : Option Nat} {i : Nat} {args : List Arg} {ghosts : List Spec} {op : HeapOp}
    (law : Lends r needs) (ty : Closed p f) (here : Stands p f m.live) (models : Models p f st m.live.store)
    (fn : p.fns[i]? = some g) (is : opOf g = some op)
    (ok : callee r p f st dst i args ghosts = some u) (quiet : gentle f (.Call dst (.Fn i) args ghosts) = true)
    (side : needs p f g m.live.store args) :
    ∃ w, serve p m op g dst i args ghosts = .ok {data := {m with live := {m.live with store := w}}} ∧
      Models p f u w ∧ Fixed p f m.live.store w := by
  simp only [callee,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded] at ok
  obtain ⟨g',fn',_,⟨which,plain⟩,z,rule,ok⟩ := ok
  rw [fn] at fn'; cases fn'
  have nat : native p g = true := which.resolve_left (by simp [opBody is])
  obtain ⟨op',e,is',decl,count,prof,small,copy⟩ := nativeParts nat
  rw [is] at is'; cases is'
  obtain ⟨enough,ty',frame⟩ := declaredParts decl
  obtain ⟨clear,clear'⟩ := quietArgs quiet
  obtain ⟨vs,looks,back,t,given,steady',views,muts,types,held,home⟩ := law.ok ty ty' models frame rule clear' side
  have ask := law.asks nat rule side op vs looks back t is given
  have len := lendLength given
  obtain ⟨ws,dead,v,ran,value,left⟩ := operateOk prof small copy (by simp [len,count]) (fun k v ty at' decl => by
    simp only [List.getElem?_map,Option.map_eq_some_iff] at decl
    obtain ⟨d,decl,rfl⟩ := decl
    exact types k v d at' decl) ask
  have size := operateLength ran
  have each : ∀ (k : Nat) x m d, ws[k]? = some x → modeOf g k = some m → g.locals[k]? = some d → Leaves p vs k m d.ty x :=
    fun k x m d at' mode decl => left k x m d.ty at' (by rw [List.getElem?_map]; exact mode) (by simp [decl])
  have low : ∀ {k m}, modeOf g k = some m → k < ws.length := by
    intro k m mode
    simp only [modeOf,Option.map_eq_some_iff] at mode
    obtain ⟨_,at',_⟩ := mode
    have := (List.getElem?_eq_some_iff.mp at').choose
    omega
  have looked : (looks.all fun (k,_) => decide (ws[k]? = vs[k]?)) = true := by
    refine List.all_eq_true.mpr fun ⟨k,q⟩ inside => ?_
    have mode : modeOf g k = some .Ref := modeMem.mp (show k ∈ viewsOf g by rw [← views]; exact List.mem_map.mpr ⟨_,inside,rfl⟩)
    have near := low mode
    have := each k ws[k] .Ref (g.locals[k]'(by omega)) (List.getElem?_eq_getElem near) mode (List.getElem?_eq_getElem (by omega))
    simp only [Leaves] at this
    simp only [decide_eq_true_eq,this]
    exact List.getElem?_eq_getElem near
  have ready : Ready p g (sizes vs) back ⟨ws ++ List.replicate (g.locals.length - vs.length) empty,dead,[]⟩ := {
    size := by simp; omega
    whole := fun k q inside => by
      have mode : modeOf g k = some .RefMut := modeMem.mp (show k ∈ mutsOf g by rw [← muts]; exact List.mem_map.mpr ⟨_,inside,rfl⟩)
      have near := low mode
      have decl := List.getElem?_eq_getElem (l := g.locals) (i := k) (by omega)
      obtain ⟨good,long⟩ := each k ws[k] .RefMut _ (List.getElem?_eq_getElem near) mode decl
      refine ⟨fun view => (by have := modeMem.mp view; rw [mode] at this; cases this),ws[k],_,?_,decl,good,fun slice => ?_⟩
      · simp [List.getElem?_append,near]
      · obtain ⟨v,at',eq⟩ := long slice
        simp [sizes,at',eq]
    keys := by rw [muts]; exact paramsNodup
    clear := fun l x far far' at' => by
      rcases padded at' with here | ⟨_,rfl⟩
      · have near := (List.getElem?_eq_some_iff.mp here).choose
        obtain ⟨m,mode⟩ : ∃ m, modeOf g l = some m := ⟨_,by
          simp only [modeOf]; rw [List.getElem?_eq_getElem (show l < g.params.length by omega)]; rfl⟩
        have := each l x m (g.locals[l]'(by omega)) here mode (List.getElem?_eq_getElem (by omega))
        cases m with
        | Ref => exact absurd (modeMem.mpr mode) far
        | RefMut => rw [muts] at far'; exact absurd (modeMem.mpr mode) far'
        | _ => exact this
      · exact noHole }
  obtain ⟨outs,r',got,fine,none⟩ := collects ready
  obtain ⟨w,stored,models',fixed⟩ := delivers (L := sizes vs) (up := {m.live with store := t}) here.views clear home ok outs v fine value
  refine ⟨{w with retired := r'.retired ++ w.retired},?_,retire models',fun l d decl slice => (lentStays given).trans (fixed l d decl slice)⟩
  have fit := hasFits ty'.ret value
  simp only [serve,bindOk,mustOk,reqOk,pureOk,Prod.exists]
  refine ⟨(),by simp [frame,plain],vs,looks,back,t,given,(),steady',ws,dead,v,ran,(),looked,
    {data := ⟨{m.live with store := {w with retired := r'.retired ++ w.retired}},m.input,m.saved,m.room+1⟩},?_,rfl⟩
  simp only [answer,bindOk,mustOk,reqOk,pureOk,Prod.exists]
  exact ⟨g,fn,outs,r',by rw [views]; exact got,(),by simp [views,none,hasLive value,fit],w,stored,rfl⟩

/-- A checked call either starts the callee or has no room left. -/
theorem calls {m : State} {dst : Option Nat} {i : Nat} {args : List Arg} {ghosts : List Spec}
    (law : Lends r needs) (all : ∀ (i : Nat) g, p.fns[i]? = some g → g.body.isSome = true → function r p g = true)
    (ty : Closed p f) (here : Stands p f m.live) (models : Models p f st m.live.store)
    (fn : p.fns[i]? = some g) (body : g.body.isSome = true)
    (ok : callee r p f st dst i args ghosts = some u) (quiet : gentle f (.Call dst (.Fn i) args ghosts) = true)
    (side : needs p f g m.live.store args) :
    function r p g = true ∧
      ((call p m dst i args ghosts = .error .limit ∧ m.room = 0) ∨
       ∃ child up, call p m dst i args ghosts = .ok {data := ⟨child,m.input,up::m.saved,m.room-1⟩} ∧ 0 < m.room ∧
        Stands p g child ∧ child.fid = i ∧ Models p g (begin g) child.store ∧
        Stands p f up ∧ typed p f up.store = true ∧ Fixed p f m.live.store up.store ∧
        ∃ L, Sized p g L child.store ∧ Waits p f g L up child.back child.dst u) := by
  simp only [callee,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded] at ok
  obtain ⟨g',fn',_,⟨_,plain⟩,z,rule,ok⟩ := ok
  rw [fn] at fn'; cases fn'
  have good := all i g fn body
  obtain ⟨enough,ty',sig,_⟩ := functionParts good
  obtain ⟨clear,clear'⟩ := quietArgs quiet
  obtain ⟨vs,looks,back,t,given,steady',views,muts,types,held,home⟩ := law.ok ty ty' models (framedOf sig) rule clear' side
  refine ⟨good,?_⟩
  have fits' : (signature g && ghosts.isEmpty) = true := by simp [sig,plain]
  rcases Nat.eq_zero_or_pos m.room with none | room
  · refine .inl ⟨?_,none⟩
    simp only [call,bindError,mustOk,reqOk,Prod.exists]
    exact .inr ⟨g,fn,.inr ⟨(),fits',.inr ⟨vs,looks,back,t,given,.inr ⟨(),steady',.inl (by simp [none,require])⟩⟩⟩⟩
  refine .inr ⟨⟨i,⟨vs ++ List.replicate (g.locals.length - vs.length) empty,[],[]⟩,looks.map (·.1),back,dst⟩,
    {m.live with store := t},?_,room,⟨fn,views,muts⟩,rfl,
    freshModels enough (lendLength given) types,⟨here.fn,here.views,here.back⟩,held,fun l _ _ _ => lentStays given,sizes vs,?_,
    delivers here.views clear home ok⟩
  · simp only [call,bindOk,mustOk,reqOk,pureOk,Prod.exists]
    exact ⟨g,fn,(),fits',vs,looks,back,t,given,(),steady',(),by simpa using room,rfl⟩
  · intro l d v _ _ at'
    rcases padded at' with here | ⟨_,rfl⟩
    · exact .inr (by simp [sizes,here])
    · exact .inl rfl

/-! Returns. -/

/-- A checked return of a callee resumes its caller in the state after the
    call. -/
theorem answers {m : State} {up : Act} {rest : List Act} {st' : St} (saved : m.saved = up::rest)
    (here : Stands p g m.live) (good : function r p g = true) (models : Models p g e t) (long : Sized p g L t)
    (ok : leave p g e = true) (value : Has p false g.ret v) (waits : Waits p f g L up m.live.back m.live.dst st') :
    ∃ w, answer p m t v = .ok {data := ⟨{up with store := w},m.input,rest,m.room+1⟩} ∧ Models p f st' w ∧ Fixed p f up.store w := by
  obtain ⟨enough,ty,_,_⟩ := functionParts good
  obtain ⟨outs,r',got,fine,none⟩ := collects (leaves enough models long ok here.back)
  obtain ⟨w,stored,models',fixed⟩ := waits outs v fine value
  refine ⟨{w with retired := r'.retired ++ w.retired},?_,retire models',fixed⟩
  have fit := hasFits ty.ret value
  simp only [answer,saved,bindOk,mustOk,reqOk,pureOk,Prod.exists,here.views]
  exact ⟨g,here.fn,outs,r',got,(),by simp [none,hasLive value,fit],w,stored,rfl⟩

/-- Each slice that a caller outside lent exclusively still has the number of
    elements that `M` gives. -/
def Rows (p : Program) (M : Nat → Nat) (s : State) : Prop := ∀ f k d, p.fns[s.live.fid]? = some f → k ∈ mutsOf f →
  f.locals[k]? = some d → sliced p d.ty = true → ∃ v, s.live.store.locals[k]? = some v ∧ v.children.length = M k

/-- A checked return of the bottom activation satisfies the end check. -/
theorem ends {m : State} (alone : m.saved = []) (here : Stands p g m.live) (good : function r p g = true)
    (models : Models p g e t) (long : Sized p g L t) (ok : leave p g e = true) (value : Has p false g.ret v) :
    answer p m t v = .ok {data := {m with live := {m.live with store := t}}, result := some v} ∧
      finish p {m with live := {m.live with store := t}} v = true ∧ Rows p L {m with live := {m.live with store := t}} := by
  obtain ⟨enough,ty,_,_⟩ := functionParts good
  have ready := leaves enough models long ok here.back
  have ids : seen (m.live.views ++ m.live.back.map (·.1)) 0 t.locals = [] := seenNone fun i v at' far => by
    simp only [Nat.zero_add,List.mem_append,not_or,here.views] at far
    exact ready.clear i v far.1 far.2 at'
  have homes : (m.live.back.all fun x => intact p g t x.1) = true := by
    refine List.all_eq_true.mpr fun ⟨k,q⟩ inside => ?_
    obtain ⟨_,x,d,at',decl,has,_⟩ := ready.whole k q inside
    simp [intact,at',decl,hasLive has,slotFits (ty.locals k d decl) has]
  refine ⟨by simp [answer,alone],?_,?_⟩
  · simp only [finish,alone,ids,hasLive value,here.fn,hasFits ty.ret value,homes,List.isEmpty_nil,Bool.and_self]
  · intro f k d fn inside decl slice
    dsimp only at fn ⊢
    rw [here.fn] at fn; cases fn
    rw [← here.back] at inside
    obtain ⟨⟨k,q⟩,within,rfl⟩ := List.mem_map.mp inside
    obtain ⟨_,x,d',at',decl',_,len⟩ := ready.whole k q within
    rw [decl] at decl'; cases decl'
    exact ⟨x,at',len slice⟩

#print axioms inner
#print axioms freshModels
#print axioms collects
#print axioms leaves
#print axioms serves
#print axioms calls
#print axioms answers
#print axioms ends
end Makoto.S1.Raw.Full.Calls
