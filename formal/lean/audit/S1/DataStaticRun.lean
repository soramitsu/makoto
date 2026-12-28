import DataStaticFlow

/-! Accepted programs. No store that a call reaches can stop with `invalid`
    or leave the control machine stuck. A call returns, stops with a language
    fault, or uses up its step, depth or evaluation budget. -/
namespace Makoto.S1.Raw.Full.Static
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {p : Program} {f : Func} {st u : St} {s t : Store} {b : Budget} {c z : Config Window}
variable {fid n k i ticks : Nat} {args : List Value} {why : Fault} {v : Value} {bytes : List UInt8} {out : Good}

/-- From an invariant, the effect at the next instruction and the control
    step that follows it stay inside the invariant, return, or name a fault. -/
theorem advance (ty : Closed p f) (inv : Inv p f c s) (room : spent machine b c = false) :
    Safe (effectAt machine engine p f s c.live.stack) (Ends p f b c) := by
  obtain ⟨alone,st,m,ok⟩ := inv
  match top : c.live.stack with
  | [] => rw [top] at ok; exact ok.elim
  | .block w::k =>
    rw [top] at ok
    have view := machine.current w
    simp only [effectAt]
    cases found : machine.fetch w with
    | none =>
      rw [found] at view
      have empty : machine.rest w = [] := by cases h : machine.rest w <;> simp_all [uncons]
      obtain ⟨o,code,fine⟩ := ok
      rw [empty] at code
      simp only [block,Option.some.injEq] at code
      subst code
      refine continues ty alone (k' := k) (n := c.ticks) (w := c.live.waited) ?_ rfl m (fine.1 st rfl)
      simp only [step,top,dispatch,found,fetch,moving,Config.set]
      trivial
    | some pair =>
      obtain ⟨x,next⟩ := pair
      rw [found] at view
      have code : machine.rest w = x :: machine.rest next := by
        cases h : machine.rest w <;> simp_all [uncons]
      have go : Flows p f (x :: machine.rest next) st (dest p f k) := by rw [← code]; exact ok
      obtain ⟨o,ok,fine⟩ := splitBlock go
      have left : c.ticks < b.steps := by
        simp only [spent,top,found,Option.isSome_some,Bool.true_and,decide_eq_false_iff_not] at room
        omega
      exact statement ty alone m top found left ok fine
  | .loop l q first::k =>
    rw [top] at ok
    cases q with
    | top =>
      have left : ¬ c.ticks + 1 > b.steps := by
        simp only [spent,top,decide_eq_false_iff_not] at room
        omega
      obtain ⟨e,sub,again⟩ := ok
      refine continues ty alone (k' := .block (machine.start l.head)::.loop l .head false::k)
        (n := c.ticks+1) (w := c.live.waited) ?_ rfl m ⟨e,sub,?_⟩
      · simp only [step,top,dispatch,phaseStep,left,if_false,moving,Config.set]
        trivial
      · show Flows p f (machine.rest (machine.start l.head)) e _
        rw [machine.init]
        exact looped again
    | head =>
      obtain ⟨u,read,leave,body⟩ := ok
      obtain ⟨q,r,eq,m⟩ := branchOk m read
      show Safe (branch s l.cond) _
      rw [eq]
      cases q with
      | true =>
        refine continues ty alone (k' := .block (machine.start l.body)::.loop l .body false::k)
          (n := c.ticks) (w := c.live.waited) ?_ rfl m (.self ?_)
        · simp only [step,top,dispatch,phaseStep,Bool.false_eq_true,if_false,if_true,moving,Config.set]
          trivial
        · show Flows p f (machine.rest (machine.start l.body)) u _
          rw [machine.init]
          exact body
      | false =>
        refine continues ty alone (k' := k) (n := c.ticks) (w := c.live.waited) ?_ rfl m leave
        simp only [step,top,dispatch,phaseStep,Bool.false_eq_true,if_false,moving,Config.set]
        trivial
    | body =>
      refine continues ty alone (k' := .loop l .top false::k) (n := c.ticks) (w := c.live.waited) ?_ rfl m
        (.self ok)
      simp only [step,top,dispatch,phaseStep,moving,Config.set]
      trivial

/-- Every store reached from an invariant satisfies it. -/
theorem remains (ty : Closed p f) (inv : Inv p f c s) (path : Live machine engine p f b k c s z t) :
    Inv p f z t := by
  induction path with
  | here => exact inv
  | @more n c z s t d go later ih =>
    have next := advance ty inv (unspent (.inl go.2.2.1))
    rw [go.1] at next
    rcases next.2 with ⟨_,_,inv⟩ | ⟨done,_⟩
    · exact ih inv
    · rw [go.2.2.1] at done; contradiction

/-- A store in the invariant fails for lack of steps or with a language fault. -/
theorem blames (ty : Closed p f) (inv : Inv p f c s) (bad : Fails machine engine p f b c s why) :
    (why = .limit ∧ spent machine b c = true) ∨ Named why := by
  cases room : spent machine b c with
  | true => exact .inl ⟨by simpa [Fails,room,engine] using bad,rfl⟩
  | false =>
    refine .inr ?_
    have next := advance ty inv room
    cases eq : effectAt machine engine p f s c.live.stack with
    | error e =>
      rw [eq] at next
      simp only [Fails,room,eq,Bool.false_eq_true,if_false] at bad
      subst bad; exact next
    | ok d =>
      rw [eq] at next
      obtain ⟨shape,next⟩ := next
      have shape : engine.shape p f d.data = true := shape
      rcases next with ⟨go,none,_⟩ | ⟨done,v,some,ends⟩
      · simp [Fails,room,eq,shape,go,none] at bad
      · have ends : engine.finish p f d.data v = true := ends
        simp [Fails,room,eq,shape,done,some,ends] at bad

/-! The entry. -/

theorem closedOf (ok : function p f = true) : Closed p f := by
  simp only [function,Bool.and_eq_true,List.all_eq_true] at ok
  exact ⟨fun l d at' => Bool.or_eq_true_iff.mpr (.inl (ok.1.1.1.2 d (List.mem_of_getElem? at')).1.2),ok.1.1.2⟩

/-- Arguments of the parameter types, complete, without a repeated identity. -/
structure Admissible (p : Program) (f : Func) (args : List Value) : Prop where
  count : args.length = f.params.length
  typed : ∀ (i : Nat) v d, args[i]? = some v → f.locals[i]? = some d → fits p false 64 d.ty v = true
  live : ∀ v ∈ args, v.live = true
  distinct : (args.flatMap Value.owners).Nodup

theorem padded {m : Nat} (at' : (args ++ List.replicate m empty)[i]? = some v) :
    args[i]? = some v ∨ (args.length ≤ i ∧ v = empty) := by
  rw [List.getElem?_append] at at'
  split at at'
  · exact .inl at'
  · rename_i far
    exact .inr ⟨by omega,(List.eq_of_mem_replicate (List.mem_of_getElem? at'))⟩

theorem startsModels (ok : function p f = true) (args' : Admissible p f args) :
    Models p f (begin f) ⟨args ++ List.replicate (f.locals.length - args.length) empty,[],[]⟩ := by
  have enough : f.params.length ≤ f.locals.length := by
    simp only [function,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1.1.1.1.1
  have count := args'.count
  have flag : ∀ l, ((List.replicate f.params.length true ++
      List.replicate (f.locals.length - f.params.length) false)[l]?).getD false = true → l < args.length := by
    intro l yes
    rw [List.getElem?_append] at yes
    split at yes
    · rename_i near; simpa [count] using near
    · rw [List.getElem?_replicate] at yes; split at yes <;> simp at yes
  constructor
  · simp; omega
  · intro l v d at' decl
    rcases padded at' with here | ⟨_,rfl⟩
    · exact widen (fitsHas (args'.typed l v d here decl))
    · exact .gap rfl
  · intro l v pi x whole at' found hole
    have near := flag l whole
    rcases padded at' with here | ⟨far,_⟩
    · have live := args'.live v (List.mem_of_getElem? here)
      exact absurd hole (liveGet live found)
    · omega
  · intro l v may at'
    rcases padded at' with here | ⟨_,rfl⟩
    · have near : l < f.params.length := by rw [← count]; exact (List.getElem?_eq_some_iff.mp here).choose
      simp [St.may,begin,List.getElem?_append,near] at may
    · exact noHole
  all_goals simp [begin]

theorem ready (ok : function p f = true) (good : Admissible p f args) :
    init p f args = some ⟨args ++ List.replicate (f.locals.length - args.length) empty,[],[]⟩ := by
  have shape := shaped (closedOf ok) (startsModels ok good)
  simp only [function,Bool.and_eq_true,decide_eq_true_eq] at ok
  have plain : slotKinds f.params.length f.locals = true := by
    have := ok.1.1.1.2
    simp only [List.all_eq_true,Bool.and_eq_true] at this
    exact slotKindsPlain (List.all_eq_true.mpr fun d inside => (this d inside).1.1)
  have enough : args.length ≤ f.locals.length := by rw [good.count]; exact ok.1.1.1.1.1
  have live : args.all Value.live = true := List.all_eq_true.mpr good.live
  have one : (args ++ List.replicate (f.locals.length - args.length) empty).flatMap Value.owners =
      args.flatMap Value.owners := by simp [noOwners]
  simp only [init,good.count,ok.1.1.1.1.2,plain,live,Option.bind_eq_bind]
  simp only [← good.count,enough,and_self,guard,if_true]
  simp [shape,Store.inventory,Store.ids,noOwners,good.distinct]

/-- An accepted function with admissible arguments starts, in its invariant. -/
theorem begun {code : Block} (ok : function p f = true) (index : p.fns[fid]? = some f) (body : f.body = some code)
    (good : Admissible p f args) (depth : 0 < b.depth) :
    ∃ c s, Begins p fid args b f c s ∧ c.live.stack = [.block (machine.start code)] := by
  have first : beginAt machine p fid = some ⟨start machine fid code,[],0⟩ := by simp [beginAt,index,body]
  exact ⟨_,_,⟨depth,index,first,by rw [← initial machine,first]; rfl,ready ok good⟩,rfl⟩

/-- Every start of an accepted function is in its invariant. The start itself
    checked the arguments. -/
theorem entered (ok : function p f = true) (begins : Begins p fid args b f c s) : Inv p f c s := by
  obtain ⟨_,index,first,_,start'⟩ := begins
  have good : Admissible p f args := by
    have ⟨inputs,distinct,shape,_⟩ := initialized start'
    simp only [init,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,Option.some.injEq] at start'
    obtain ⟨_,⟨count,_⟩,_,_,_,_,_,live,_,_,rfl⟩ := start'
    simp only [List.all_eq_true] at live
    refine ⟨count,fun i v d here decl => ?_,live,by rw [← inputs]; exact distinct⟩
    simp only [Full.typed,Bool.and_eq_true,zipAll] at shape
    have near := (List.getElem?_eq_some_iff.mp here).choose
    have wide := fitsHas (shape.2 i v d (by rw [List.getElem?_append_left near]; exact here) decl)
    exact slotFits ((closedOf ok).locals i d decl) (complete wide (live v (List.mem_of_getElem? here)))
  rw [ready ok good] at start'
  cases start'
  simp only [beginAt,index,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at first
  obtain ⟨code,body,rfl⟩ := first
  refine ⟨rfl,begin f,startsModels ok good,?_⟩
  show Flows p f (machine.rest (machine.start code)) (begin f) _
  rw [machine.init]
  simp only [function,body,Bool.and_eq_true] at ok
  have last := ok.2
  split at last <;> try contradiction
  rename_i eq
  exact ⟨_,eq,by simp,by simp⟩

theorem ofAccepts (ok : accepts p = true) (index : p.fns[fid]? = some f) (first : beginAt machine p fid = some c) :
    function p f = true := by
  have := List.all_eq_true.mp ok f (List.mem_of_getElem? index)
  simp only [Bool.or_eq_true,Option.isNone_iff_eq_none] at this
  refine this.resolve_left fun none => ?_
  simp [beginAt,index,none] at first

/-! The theorems. -/

/-- No reached store of an accepted program stops with `invalid`. -/
theorem neverInvalid (ok : accepts p = true) (begins : Begins p fid args b f c s)
    (path : Live machine engine p f b k c s z t) (bad : Fails machine engine p f b z t why) :
    (why = .limit ∧ spent machine b z = true) ∨
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable] := by
  have good := ofAccepts ok begins.2.1 begins.2.2.1
  exact (blames (closedOf good) (remains (closedOf good) (entered good begins) path) bad).imp id named.mp

/-- What can happen next at a reached store. -/
theorem progress (ok : accepts p = true) (begins : Begins p fid args b f c s)
    (path : Live machine engine p f b k c s z t) :
    (∃ d, Go machine engine p f b z t d) ∨
    (∃ d v, effectAt machine engine p f t z.live.stack = .ok d ∧ d.result = some v ∧
      (step machine p b d.advice z).status = .returned ∧ finish p f d.data v = true) ∨
    spent machine b z = true ∨
    ∃ e, effectAt machine engine p f t z.live.stack = .error e ∧
      e ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable] := by
  have good := ofAccepts ok begins.2.1 begins.2.2.1
  have inv := remains (closedOf good) (entered good begins) path
  cases room : spent machine b z with
  | true => exact .inr (.inr (.inl rfl))
  | false =>
    have next := advance (closedOf good) inv room
    cases eq : effectAt machine engine p f t z.live.stack with
    | error e => rw [eq] at next; exact .inr (.inr (.inr ⟨e,rfl,named.mp next⟩))
    | ok d =>
      rw [eq] at next
      rcases next with ⟨shape,⟨go,none,_⟩ | ⟨done,v,some,ends⟩⟩
      · exact .inl ⟨d,eq,shape,go,none⟩
      · exact .inr (.inl ⟨d,v,rfl,some,done,ends⟩)

/-- A call with admissible arguments returns, names a language fault, or runs
    out of its depth, its steps or its evaluation fuel. -/
theorem outcome {code : Block} (ok : accepts p = true) (index : p.fns[fid]? = some f) (body : f.body = some code)
    (good : Admissible p f args) :
    (∃ out, enter p fid args b n = .success out) ∨
    ∃ why i ticks, enter p fid args b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] := by
  cases result : enter p fid args b n with
  | success out => exact .inl ⟨out,rfl⟩
  | rejected why i ticks =>
    refine .inr ⟨why,i,ticks,rfl,?_⟩
    rcases Nat.eq_zero_or_pos b.depth with zero | depth
    · simp [enter,zero] at result
      simp [← result.1]
    · have fine : function p f = true := ofAccepts (c := ⟨start machine fid code,[],0⟩) ok index
        (by simp [beginAt,index,body])
      obtain ⟨c,s,begins,_⟩ := begun fine index body good depth
      obtain ⟨k,z,t,_,path,stops,_⟩ := refused begins result
      rcases stops.2 with ⟨_,eq,_⟩ | ⟨_,_,bad⟩
      · simp [eq,engine]
      · rcases neverInvalid ok begins path bad with ⟨rfl,_⟩ | known
        · simp
        · exact List.mem_append_left [Fault.limit] known

/-- With fuel above the rank, `limit` means the step or depth budget. -/
theorem decided {code : Block} (ok : accepts p = true) (index : p.fns[fid]? = some f) (body : f.body = some code)
    (good : Admissible p f args) (depth : 0 < b.depth)
    (enough : rank b (⟨start machine fid code,[],0⟩ : Config Window) < n)
    (bad : enter p fid args b n = .rejected why i ticks) :
    why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable] ∨
      ∃ k c s z t, Begins p fid args b f c s ∧ Live machine engine p f b k c s z t ∧
        why = .limit ∧ spent machine b z = true := by
  have first : beginAt machine p fid = some ⟨start machine fid code,[],0⟩ := by simp [beginAt,index,body]
  obtain ⟨c,s,begins,_⟩ := begun (ofAccepts ok index first) index body good depth
  obtain ⟨k,z,t,_,path,stops,_⟩ := refused begins bad
  have bound := (reached begins path).2.2.2
  have eq := begins.2.2.1
  rw [first] at eq; cases eq
  rcases stops.2 with ⟨none,_,_⟩ | ⟨_,_,bad⟩
  · omega
  · exact (neverInvalid ok begins path bad).symm.imp id fun ⟨a,b⟩ => ⟨k,_,s,z,t,begins,path,a,b⟩

/-- The same from package bytes, with what a return guarantees: every
    argument identity is returned or retired exactly once. -/
theorem fromBytes {code : Block} (read : decode bytes = some p) (ok : accepts p = true)
    (index : p.fns[fid]? = some f) (body : f.body = some code) (good : Admissible p f args) :
    (∃ out, entry bytes fid args b n = .success out ∧ Ensures p fid args b n out ∧
      out.memory.ids = [] ∧
      (out.value.owners ++ out.memory.retired).Perm (args.flatMap Value.owners) ∧
      (out.value.owners ++ out.memory.retired).Nodup) ∨
    ∃ why i ticks, entry bytes fid args b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] := by
  have same : entry bytes fid args b n = enter p fid args b n := by simp [entry,read]
  rcases outcome (b := b) (n := n) ok index body good with ⟨out,done⟩ | bad
  · refine .inl ⟨out,by rw [same,done],?_⟩
    obtain ⟨q,only,all⟩ := sound (by rw [same,done] : entry bytes fid args b n = .success out)
    have eq : q = p := (unique read q).mp ((only q).mpr rfl)
    subst q
    exact ⟨all,all.choose_spec.choose_spec.choose_spec.2.2.2.2.1,
      all.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1,
      all.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.1⟩
  · rw [same]; exact .inr bad

#print axioms advance
#print axioms begun
#print axioms neverInvalid
#print axioms progress
#print axioms outcome
#print axioms decided
#print axioms fromBytes
end Makoto.S1.Raw.Full.Static
