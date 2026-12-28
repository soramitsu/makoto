import DataCallFlow

/-! Accepted programs with calls. No stack that a run reaches can stop with
    `invalid` or leave the control machine stuck. The theorems hold for any
    lawful rule for arguments. A rule may leave an obligation on the store
    before a call, which then is a premise about the reached stores. -/
namespace Makoto.S1.Raw.Full.Calls
open Schema Static
set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev Needs := Program → Func → Func → Store → List Arg → Prop

/-- The obligation of the call that runs next, if a call runs next. -/
def Owes (needs : Needs) (p : Program) (c : Config Window) (s : State) : Prop :=
  ∀ w k x next dst i args ghosts f g, c.live.stack = .block w::k → machine.fetch w = some (x,next) →
    x.kind = .Call dst (.Fn i) args ghosts → p.fns[s.live.fid]? = some f → p.fns[i]? = some g →
    needs p f g s.live.store args

variable {p : Program} {f : Func} {r : Rule} {needs : Needs} {st u : St} {s t : State} {m : Store} {b : Budget}
variable {c z : Config Window} {fid n k i ticks : Nat} {args : List Value} {why : Fault} {v : Value}
variable {bytes : List UInt8} {out : Good} {M : Nat → Nat}

theorem condStill {o : Operand} (ok : operand p f st o = some (.Bool,u)) : moved o = [] := by
  cases o with
  | Move l =>
    simp only [operand,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true] at ok
    obtain ⟨d,_,_,⟨_,no⟩,_,_,bool,_⟩ := ok
    rw [bool] at no
    simp [copies,free] at no
  | _ => rfl

/-- From an invariant, the effect at the next instruction and the control
    step that follows it stay inside the invariant, return, name a fault, or
    meet the depth limit. -/
theorem advance (law : Lends r needs)
    (all : ∀ (i : Nat) g, p.fns[i]? = some g → g.body.isSome = true → function r p g = true)
    (inv : Inv r p M c s) (both : Synced b c s) (side : Owes needs p c s) (room : spent machine b c = false)
    {h : Func} : Held s (effectAt machine engine p h s c.live.stack) (Ends r p M b c) := by
  obtain ⟨L,⟨f,st,here,good,m,long,ok⟩,below⟩ := inv.both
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
      refine continues (d := {data := s.live.store}) below here good (k' := k) (n := c.ticks) (w := c.live.waited) ?_ rfl m long
        (fine.1 st rfl)
      simp only [step,top,dispatch,found,fetch,moving,Config.set]
      trivial
    | some pair =>
      obtain ⟨x,next⟩ := pair
      rw [found] at view
      have code : machine.rest w = x :: machine.rest next := by
        cases h : machine.rest w <;> simp_all [uncons]
      have go : Flows r p f (x :: machine.rest next) st (dest r p f k) := by rw [← code]; exact ok
      obtain ⟨o,ok,fine⟩ := splitBlock go
      have left : c.ticks < b.steps := by
        simp only [spent,top,found,Option.isSome_some,Bool.true_and,decide_eq_false_iff_not] at room
        omega
      exact statement law all below both here good m long top found left ok fine fun dst i args ghosts g kind fn =>
        side w k x next dst i args ghosts f g top found kind here.fn fn
  | .loop l q first::k =>
    rw [top] at ok
    cases q with
    | top =>
      have left : ¬ c.ticks + 1 > b.steps := by
        simp only [spent,top,decide_eq_false_iff_not] at room
        omega
      obtain ⟨e,sub,again⟩ := ok
      refine continues (d := {data := s.live.store}) below here good (k' := .block (machine.start l.head)::.loop l .head false::k)
        (n := c.ticks+1) (w := c.live.waited) ?_ rfl m long ⟨e,sub,?_⟩
      · simp only [step,top,dispatch,phaseStep,left,if_false,moving,Config.set]
        trivial
      · show Flows r p f (machine.rest (machine.start l.head)) e _
        rw [machine.init]
        exact looped again
    | head =>
      obtain ⟨u,read,leave,body⟩ := ok
      obtain ⟨q,t,eq,m⟩ := branchOk m read
      have eq : engine.branch s l.cond = .ok (lifted s {data := t, advice := {condition := q}}) := by
        simp only [engine,branch,bindOk,reqOk,pureOk]
        exact ⟨(),by simp [condStill read],_,eq,rfl⟩
      have still : Sized p f L t := long.fixed fun _ _ _ _ => by
        have ran := eq
        simp only [engine,branch,bindOk,reqOk,pureOk] at ran
        obtain ⟨_,_,_,ran,same⟩ := ran
        simp only [Full.branch,bindOk,mustOk] at ran
        obtain ⟨_,read,ran⟩ := ran
        split at ran <;> try contradiction
        cases ran; cases same
        exact operandStays read
      show Held s (engine.branch s l.cond) _
      rw [eq]
      cases q with
      | true =>
        refine continues below here good (k' := .block (machine.start l.body)::.loop l .body false::k)
          (n := c.ticks) (w := c.live.waited) ?_ rfl m still (.self ?_)
        · simp only [step,top,dispatch,phaseStep,Bool.false_eq_true,if_false,if_true,moving,Config.set]
          trivial
        · show Flows r p f (machine.rest (machine.start l.body)) u _
          rw [machine.init]
          exact body
      | false =>
        refine continues below here good (k' := k) (n := c.ticks) (w := c.live.waited) ?_ rfl m still leave
        simp only [step,top,dispatch,phaseStep,Bool.false_eq_true,if_false,moving,Config.set]
        trivial
    | body =>
      refine continues (d := {data := s.live.store}) below here good (k' := .loop l .top false::k) (n := c.ticks)
        (w := c.live.waited) ?_ rfl m long (.self ok)
      simp only [step,top,dispatch,phaseStep,moving,Config.set]
      trivial

/-- Every stack reached from an invariant satisfies it. -/
theorem remains (law : Lends r needs)
    (all : ∀ (i : Nat) g, p.fns[i]? = some g → g.body.isSome = true → function r p g = true)
    (inv : Inv r p M c s) (both : Synced b c s) (path : Live machine engine p f b k c s z t)
    (side : ∀ k z t, Live machine engine p f b k c s z t → Owes needs p z t) : Inv r p M z t := by
  induction path with
  | here => exact inv
  | @more n c z s t d go later ih =>
    have next := advance law all inv both (side 0 c s (.here c s)) (unspent (.inl go.2.2.1)) (h := f)
    rw [go.1] at next
    rcases next.2 with ⟨_,_,inv⟩ | ⟨done,_⟩
    · exact ih inv (synced both go) fun k z t path => side (k+1) z t (.more go path)
    · rw [go.2.2.1] at done; contradiction

/-- Why a stack in the invariant fails. The step budget and the depth budget
    are the only limits. -/
theorem blames (law : Lends r needs)
    (all : ∀ (i : Nat) g, p.fns[i]? = some g → g.body.isSome = true → function r p g = true)
    (inv : Inv r p M c s) (both : Synced b c s) (side : Owes needs p c s) (bad : Fails machine engine p f b c s why) :
    (why = .limit ∧ (spent machine b c = true ∨ (step machine p b {} c).status = .abort .depth)) ∨ Named why := by
  cases room : spent machine b c with
  | true => exact .inl ⟨by simpa [Fails,room,engine] using bad,.inl rfl⟩
  | false =>
    have next := advance law all inv both side room (h := f)
    cases eq : effectAt machine engine p f s c.live.stack with
    | error e =>
      rw [eq] at next
      simp only [Fails,room,eq,Bool.false_eq_true,if_false] at bad
      subst bad
      rcases next with known | ⟨rfl,_⟩
      · exact .inr known
      · exact .inl ⟨rfl,.inr (deepest both room eq).1⟩
    | ok d =>
      rw [eq] at next
      obtain ⟨shape',next⟩ := next
      have shape' : engine.shape p f d.data = true := shape'
      rcases next with ⟨go,none,_⟩ | ⟨done,v,some,ends,_⟩
      · simp [Fails,room,eq,shape',go,none] at bad
      · have ends : engine.finish p f d.data v = true := ends
        simp [Fails,room,eq,shape',done,some,ends] at bad

/-! The entry. -/

theorem checkedAll (ok : accepts r p = true) :
    ∀ (i : Nat) g, p.fns[i]? = some g → g.body.isSome = true → function r p g = true := by
  intro i g fn body
  have := List.all_eq_true.mp ok g (List.mem_of_getElem? fn)
  simp only [Bool.or_eq_true,Option.isNone_iff_eq_none] at this
  exact this.resolve_left fun none => by simp [none] at body

theorem ready (ok : function r p f = true) (good : Admissible p f args) :
    prepare p f args = some ⟨args ++ List.replicate (f.locals.length - args.length) empty,[],[]⟩ := by
  obtain ⟨enough,ty,sig,_⟩ := functionParts ok
  have shape := shaped ty (freshModels enough good.count fun i v d a b =>
    complete (fitsHas (good.typed i v d a b)) (good.live v (List.mem_of_getElem? a)))
  simp only [signature,framed,Bool.and_eq_true] at sig
  have order : ((f.params.map fun q => if q.mode = .Ghost then q else {q with mode := .Value}).zipIdx.all
      fun (q,i) => q.localId == i && decide (q.mode = .Value)) = true := by
    refine List.all_eq_true.mpr fun ⟨q,i⟩ inside => ?_
    have at' := List.mk_mem_zipIdx_iff_getElem?.mp inside
    simp only [List.getElem?_map,Option.map_eq_some_iff] at at'
    obtain ⟨q,at',rfl⟩ := at'
    have := List.all_eq_true.mp sig.2.1.2 (q,i) (List.mk_mem_zipIdx_iff_getElem?.mpr at')
    simp only [Bool.and_eq_true,decide_eq_true_eq] at this
    simp [this.1,this.2]
  have few : args.length ≤ f.locals.length := by rw [good.count]; exact enough
  have live : args.all Value.live = true := List.all_eq_true.mpr good.live
  have shape' : typed p {f with params := f.params.map fun q => if q.mode = .Ghost then q else {q with mode := .Value}}
      ⟨args ++ List.replicate (f.locals.length - args.length) empty,[],[]⟩ = true := shape
  simp only [prepare,init,List.length_map,good.count,order,sig.2.2,live,Option.bind_eq_bind]
  simp only [← good.count,few,and_self,guard,if_true]
  simp [shape',Store.inventory,Store.ids,noOwners,good.distinct]

theorem begun {code : Block} (ok : function r p f = true) (index : p.fns[fid]? = some f) (body : f.body = some code)
    (good : Admissible p f args) (depth : 0 < b.depth) :
    ∃ m, Begins p fid args b f ⟨start machine fid code,[],0⟩ m := by
  have first : beginAt machine p fid = some ⟨start machine fid code,[],0⟩ := by simp [beginAt,index,body]
  exact ⟨_,depth,index,first,by rw [← initial machine,first]; rfl,ready ok good⟩

/-- Every start of an accepted function is in the invariant. The start itself
    checked the arguments. -/
theorem entered (ok : function r p f = true) (begins : Begins p fid args b f c m)
    (input : Oracle := noInput) : Inv r p (sizes m.locals) c (boot f fid m b input) := by
  obtain ⟨_,index,first,_,start'⟩ := begins
  obtain ⟨enough,ty,_,code,body,checked⟩ := functionParts ok
  obtain ⟨rfl,count,_,live,_,shape⟩ := prepared start'
  simp only [beginAt,index,body,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq] at first
  subst first
  refine ⟨sizes _,⟨f,begin f,⟨index,rfl,mutsBack⟩,ok,freshModels enough count ?_,sizedOwn,?_⟩,rfl⟩
  · intro i v d here decl
    simp only [Full.typed,Bool.and_eq_true,zipAll] at shape
    have near := (List.getElem?_eq_some_iff.mp here).choose
    have wide := fitsHas (shape.2 i v d (by rw [List.getElem?_append_left near]; exact here) decl)
    exact complete wide (live v (List.mem_of_getElem? here))
  · show Flows r p f (machine.rest (machine.start code)) (begin f) _
    rw [machine.init]
    exact ⟨_,checked,by simp,by simp⟩

theorem ofAccepts (ok : accepts r p = true) (index : p.fns[fid]? = some f) (first : beginAt machine p fid = some c) :
    function r p f = true := by
  refine checkedAll ok fid f index ?_
  simp only [beginAt,index,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at first
  obtain ⟨_,body,_⟩ := first
  simp [body]

/-! The theorems. -/

/-- The obligations that a rule leaves at every reached call. -/
def Obliged (needs : Needs) (p : Program) (f : Func) (b : Budget) (c : Config Window) (s : State) : Prop :=
  ∀ k z t, Live machine engine p f b k c s z t → Owes needs p z t

variable {input : Oracle}

/-- No reached stack of an accepted program stops with `invalid`. -/
theorem neverInvalid (law : Lends r needs) (ok : accepts r p = true) (begins : Begins p fid args b f c m)
    (side : Obliged needs p f b c (boot f fid m b input)) (path : Live machine engine p f b k c (boot f fid m b input) z t)
    (bad : Fails machine engine p f b z t why) :
    (why = .limit ∧ (spent machine b z = true ∨ (step machine p b {} z).status = .abort .depth)) ∨
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable] := by
  have good := ofAccepts ok begins.2.1 begins.2.2.1
  have both := bootSynced (input := input) (f := f) (m := m) begins.1 begins.2.2.1
  exact (blames law (checkedAll ok) (remains law (checkedAll ok) (entered good begins input) both path side)
    (reachesSynced both path) (side _ _ _ path) bad).imp id Static.named.mp

/-- What can happen next at a reached stack. -/
theorem progress (law : Lends r needs) (ok : accepts r p = true) (begins : Begins p fid args b f c m)
    (side : Obliged needs p f b c (boot f fid m b input)) (path : Live machine engine p f b k c (boot f fid m b input) z t) :
    (∃ d, Go machine engine p f b z t d) ∨
    (∃ d v, effectAt machine engine p f t z.live.stack = .ok d ∧ d.result = some v ∧
      (step machine p b d.advice z).status = .returned ∧ finish p d.data v = true) ∨
    spent machine b z = true ∨ (step machine p b {} z).status = .abort .depth ∨
    ∃ e, effectAt machine engine p f t z.live.stack = .error e ∧
      e ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable] := by
  have good := ofAccepts ok begins.2.1 begins.2.2.1
  have both := bootSynced (input := input) (f := f) (m := m) begins.1 begins.2.2.1
  have inv := remains law (checkedAll ok) (entered good begins input) both path side
  cases room : spent machine b z with
  | true => exact .inr (.inr (.inl rfl))
  | false =>
    have next := advance law (checkedAll ok) inv (reachesSynced both path) (side _ _ _ path) room (h := f)
    cases eq : effectAt machine engine p f t z.live.stack with
    | error e =>
      rw [eq] at next
      rcases next with known | ⟨rfl,_⟩
      · exact .inr (.inr (.inr (.inr ⟨e,rfl,Static.named.mp known⟩)))
      · exact .inr (.inr (.inr (.inl (deepest (reachesSynced both path) room eq).1)))
    | ok d =>
      rw [eq] at next
      rcases next with ⟨shape',⟨go,none,_⟩ | ⟨done,v,some,ends,_⟩⟩
      · exact .inl ⟨d,eq,shape',go,none⟩
      · exact .inr (.inl ⟨d,v,rfl,some,done,ends⟩)

/-- The slices that a caller outside lends exclusively keep their numbers of
    elements. -/
def Lengths (p : Program) (f : Func) (args : List Value) (out : Good) : Prop := ∀ k ∈ mutsOf f, ∀ d,
  f.locals[k]? = some d → sliced p d.ty = true → ∃ v, out.memory.live.store.locals[k]? = some v ∧ v.children.length = sizes args k

theorem lengths (law : Lends r needs) (ok : accepts r p = true) (begins : Begins p fid args b f c m)
    (side : Obliged needs p f b c (boot f fid m b input)) (ran : enter p fid args b n input = .success out) : Lengths p f args out := by
  have good := ofAccepts ok begins.2.1 begins.2.2.1
  have both := bootSynced (input := input) (f := f) (m := m) begins.1 begins.2.2.1
  rw [starts begins] at ran
  obtain ⟨_,z,t,d,path,room,eff,back,data⟩ := lastStep ran
  have next := advance law (checkedAll ok) (remains law (checkedAll ok) (entered good begins input) both path side)
    (reachesSynced both path) (side _ _ _ path) room (h := f)
  rw [eff] at next
  rcases next.2 with ⟨go,_⟩ | ⟨_,v,_,fin,rows⟩
  · rw [back] at go; cases go
  · rw [data] at fin rows
    obtain ⟨bottom,depth⟩ := runKeeps ran
    simp only [finish,Bool.and_eq_true,List.isEmpty_iff] at fin
    have eq := (onlyBottom bottom depth fin.1.1.1).1
    intro k inside e decl slice
    obtain ⟨x,at',len⟩ := rows f k e (by rw [eq]; exact begins.2.1) inside decl slice
    refine ⟨x,at',len.trans ?_⟩
    obtain ⟨rfl,count,_⟩ := prepared begins.2.2.2.2
    obtain ⟨i,_,here,_,rfl⟩ := paramsMem.mp inside
    have near := (List.getElem?_eq_some_iff.mp here).choose
    simp only [sizes]
    rw [List.getElem?_append_left (by omega)]

/-- A call from outside returns, names a language fault, or runs out of its
    depth, its steps or its evaluation fuel. -/
theorem outcome {code : Block} (law : Lends r needs) (ok : accepts r p = true) (index : p.fns[fid]? = some f)
    (body : f.body = some code) (good : Admissible p f args)
    (side : ∀ c m, Begins p fid args b f c m → Obliged needs p f b c (boot f fid m b input)) :
    (∃ out, enter p fid args b n input = .success out) ∨
    ∃ why i ticks, enter p fid args b n input = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] := by
  cases result : enter p fid args b n input with
  | success out => exact .inl ⟨out,rfl⟩
  | rejected why i ticks =>
    refine .inr ⟨why,i,ticks,rfl,?_⟩
    rcases Nat.eq_zero_or_pos b.depth with zero | depth
    · simp [enter,zero] at result
      simp [← result.1]
    · have fine := checkedAll ok fid f index (by simp [body])
      obtain ⟨m,begins⟩ := begun fine index body good depth
      obtain ⟨k,z,t,_,path,stops,_⟩ := refused begins result
      rcases stops.2 with ⟨_,eq,_⟩ | ⟨_,_,bad⟩
      · simp [eq,engine]
      · rcases neverInvalid law ok begins (side _ m begins) path bad with ⟨rfl,_⟩ | known
        · simp
        · exact List.mem_append_left [Fault.limit] known

/-- With fuel above the rank, `limit` means the step or the depth budget. -/
theorem decided {code : Block} (law : Lends r needs) (ok : accepts r p = true) (index : p.fns[fid]? = some f)
    (body : f.body = some code) (good : Admissible p f args)
    (side : ∀ c m, Begins p fid args b f c m → Obliged needs p f b c (boot f fid m b input)) (depth : 0 < b.depth)
    (enough : rank b (⟨start machine fid code,[],0⟩ : Config Window) < n)
    (bad : enter p fid args b n input = .rejected why i ticks) :
    why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable] ∨
      ∃ k c m z t, Begins p fid args b f c m ∧ Live machine engine p f b k c (boot f fid m b input) z t ∧
        why = .limit ∧ (spent machine b z = true ∨ (step machine p b {} z).status = .abort .depth) := by
  have fine := checkedAll ok fid f index (by simp [body])
  obtain ⟨m,begins⟩ := begun fine index body good depth
  obtain ⟨k,z,t,_,path,stops,_⟩ := refused begins bad
  have bound := (reached begins path).2.2.2.1
  rcases stops.2 with ⟨none,_,_⟩ | ⟨_,_,bad⟩
  · omega
  · exact (neverInvalid law ok begins (side _ m begins) path bad).symm.imp id fun ⟨a,b⟩ => ⟨k,_,m,z,t,begins,path,a,b⟩

/-- The same from package bytes, with what a return guarantees: every
    argument identity is returned, retired or given back exactly once. -/
theorem fromBytes {code : Block} (read : decode bytes = some p) (law : Lends r needs) (ok : accepts r p = true)
    (index : p.fns[fid]? = some f) (body : f.body = some code)
    (good : Admissible p f args) (side : ∀ c m, Begins p fid args b f c m → Obliged needs p f b c (boot f fid m b input)) :
    (∃ out, entry bytes fid args b n input = .success out ∧ Ensures p fid args b n out input ∧ Lengths p f args out) ∨
    ∃ why i ticks, entry bytes fid args b n input = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] := by
  have same : entry bytes fid args b n input = enter p fid args b n input := by simp [entry,read]
  rcases outcome (b := b) (n := n) law ok index body good side with ⟨out,done⟩ | bad
  · obtain ⟨g,c,m,begins,_⟩ := opened done
    obtain rfl : g = f := Option.some.inj (begins.2.1.symm.trans index)
    exact .inl ⟨out,by rw [same,done],ensured done,lengths law ok begins (side c m begins) done⟩
  · rw [same]; exact .inr bad

/-! Value arguments. The rule `values` leaves no obligation. -/

theorem lendValues {e : Nat → Bool} {k : Nat} {as : List Arg} {os : List Operand} {qs : List Param} {s : Store} (read : operandsOf as = some os)
    (modes : ∀ q ∈ qs, q.mode = .Value) (len : qs.length = os.length) :
    lend p e s k qs as = (readAll s os).map fun (vs,t) => (vs,[],[],t) := by
  induction qs generalizing s k as os with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp len.symm
    cases as with
    | nil => rfl
    | cons a as => cases a <;> simp [operandsOf] at read
  | cons q qs ih =>
    cases as with
    | nil => simp only [operandsOf,Option.some.injEq] at read; subst read; simp at len
    | cons a as =>
      cases a <;> simp only [operandsOf,Option.map_eq_some_iff,reduceCtorEq] at read
      obtain ⟨os,read,rfl⟩ := read
      have mode := modes q (by simp)
      simp only [lend,readAll,mode,pass]
      cases one : readOperand s _ with
      | none => rfl
      | some pair =>
        obtain ⟨v,t⟩ := pair
        simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def]
        rw [ih read (fun q h => modes q (by simp [h])) (by simpa using len)]
        cases readAll t os <;> rfl

/-- An operation without loans requires nothing. -/
theorem valuesAsk (nat : native p f = true) (modes : ∀ q ∈ f.params, q.mode = .Value) {s : Store} {as : List Arg} :
    Asks p f s as := by
  intro op vs looks back t is given
  obtain ⟨op',e,is',_,_,prof,_⟩ := nativeParts nat
  rw [is] at is'; cases is'
  cases op <;> simp only [profile,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at prof
  case VecNew => rfl
  all_goals
    have at' := congrArg (·[0]?) prof.1
    simp only [List.getElem?_cons_zero,List.getElem?_map] at at'
    obtain ⟨q,here,mode⟩ := Option.map_eq_some_iff.mp at'.symm
    rw [modes q (List.mem_of_getElem? here)] at mode
    cases mode

theorem valuesLend : Lends values fun _ _ _ _ _ => True where
  asks := by
    intro p f g st u s args nat ok _
    simp only [values,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,Option.some.injEq,
      Prod.exists] at ok
    obtain ⟨_,_,_,_,_,_,⟨modes,_⟩,_⟩ := ok
    exact valuesAsk nat (by simpa using modes)
  ok := by
    intro p f g st u s args ty _ m sig ok _ _
    simp only [values,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,Option.some.injEq,
      Prod.exists] at ok
    obtain ⟨os,read,ts,z,types,_,⟨modes,kinds,arity⟩,rfl⟩ := ok
    have modes : ∀ q ∈ g.params, q.mode = .Value := by simpa using modes
    obtain ⟨vs,t,reads,len,len',good,m'⟩ := operandsOk m types
    refine ⟨vs,[],[],t,by rw [lendValues read modes (by omega),reads]; rfl,by simp [steady],
      (noParams modes (by simp)).symm,(noParams modes (by simp)).symm,?_,shaped ty m',?_⟩
    · intro i v d at' decl
      have low : i < g.params.length := by
        have := (List.getElem?_eq_some_iff.mp at').choose
        omega
      exact good i v d.ty at' (by rw [kinds]; simp [low,decl])
    · intro outs back
      obtain rfl : outs = [] := by simpa using back.1
      exact ⟨t,rfl,m',fun _ _ _ _ => .refl⟩

theorem noDuty {c : Config Window} {s : State} : Obliged (fun _ _ _ _ _ => True) p f b c s :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial

/-- Calls with value arguments, from package bytes. -/
theorem valuesFromBytes {code : Block} (read : decode bytes = some p) (ok : accepts values p = true)
    (index : p.fns[fid]? = some f) (body : f.body = some code)
    (good : Admissible p f args) (input : Oracle := noInput) :
    (∃ out, entry bytes fid args b n input = .success out ∧ Ensures p fid args b n out input ∧ Lengths p f args out) ∨
    ∃ why i ticks, entry bytes fid args b n input = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] :=
  fromBytes read valuesLend ok index body good fun _ _ _ => noDuty

#print axioms advance
#print axioms neverInvalid
#print axioms progress
#print axioms lengths
#print axioms outcome
#print axioms decided
#print axioms fromBytes
#print axioms valuesLend
#print axioms valuesFromBytes
end Makoto.S1.Raw.Full.Calls
