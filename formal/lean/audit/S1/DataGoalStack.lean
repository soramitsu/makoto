import DataGoalSound
import DataCallSafe

/-! Programs whose functions call each other with values, shared loans and exclusive loans. A run is a
    stack of activations. If the obligations of every function are valid, each
    call establishes the precondition of its callee, and each return the
    postcondition that the caller assumed. The proof is by induction on the
    evaluation fuel. It says nothing about termination. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable [Meaning]

variable {rule : Calls.Rule} {p : Program} {f g h : Func} {Q Q0 : Store → Value → Prop} {b : Budget} {M : Nat → Nat} {n m N i fid : Nat}
variable {c : Config Window} {S : Calls.State} {s t u : Store} {k r : Spine Window} {w next : Window} {x : Stmt} {v : Value}
variable {args' : List Arg} {ghosts : List Spec} {e : Fault} {d : Calls.Change} {vs args : List Value} {os : List Operand} {dst : Option Nat} {bytes : List UInt8}

/-! Reading operands. -/

theorem oneLive {o : Operand} (read : readOperand s o = some (v,t)) : v.live = true := by
  cases o with
  | Const c =>
    simp only [readOperand,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at read
    obtain ⟨x,ok,eq⟩ := read
    cases eq
    cases c with
    | Unit => cases ok; exact liveScalar (by simp)
    | Bool q => cases ok; exact liveScalar (by simp)
    | Int i t =>
      simp only [constant,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨_,_,_,_,rfl⟩ := ok
      exact liveScalar (by simp)
    | Bytes => contradiction
  | Copy l | Move l =>
    simp only [readOperand,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at read
    obtain ⟨x,got,_,_,eq⟩ := read
    cases eq
    exact (loadSlot got).2

theorem allLive (read : readAll s os = some (vs,t)) : vs.length = os.length ∧ ∀ v ∈ vs, v.live = true := by
  induction os generalizing s vs with
  | nil => simp only [readAll,Option.some.injEq,Prod.mk.injEq] at read; obtain ⟨rfl,_⟩ := read; simp
  | cons o os ih =>
    simp only [readAll,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at read
    obtain ⟨⟨v,w⟩,first,⟨vs,u⟩,more,rfl,rfl⟩ := read
    obtain ⟨len,all⟩ := ih more
    refine ⟨by simp [len],fun x inside => ?_⟩
    rcases List.mem_cons.mp inside with rfl | inside
    · exact oneLive first
    · exact all x inside

/-- What a call passes. Every value is complete. -/
theorem lentLive {e : Nat → Bool} {k : Nat} {qs : List Param} {args : List Arg} {looks : Calls.Loans} {back : Calls.Targets}
    (given : Calls.lend p e s k qs args = some (vs,looks,back,t)) : vs.length = qs.length ∧ ∀ v ∈ vs, v.live = true := by
  refine ⟨Calls.lendLength given,?_⟩
  induction qs generalizing k args vs looks back s t with
  | nil =>
    cases args <;> simp only [Calls.lend,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at given
    obtain ⟨rfl,_⟩ := given
    simp
  | cons q qs ih =>
    cases args with
    | nil => simp [Calls.lend] at given
    | cons a args =>
      simp only [Calls.lend,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
        Prod.mk.injEq,Prod.exists] at given
      obtain ⟨v,x,y,w,first,vs,xs,ys,_,more,rfl,_⟩ := given
      have all := ih more
      have live : v.live = true := by
        generalize q.mode = m at first
        cases m <;> cases a <;> simp only [Calls.pass,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq,Prod.mk.injEq,Prod.exists,reduceCtorEq] at first
        case Value.Value => obtain ⟨_,_,read,rfl,_⟩ := first; exact oneLive read
        case Ref.Shared =>
          obtain ⟨_,seen,rfl,_⟩ := first
          unfold view at seen
          split at seen
          · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at seen
            obtain ⟨_,_,_,live,rfl⟩ := seen; exact live
          · simp only [load,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at seen
            obtain ⟨_,_,_,live,rfl⟩ := seen; exact live
        case Ref.Const =>
          obtain ⟨_,_,xs,_,rfl,_⟩ := first
          exact Constant.live xs
        case RefMut.Scratch =>
          obtain ⟨_,_,rfl,_⟩ := first
          simp [Calls.scratchBytes,Static.liveNode,number,List.mem_replicate]
        case RefMut.Mut =>
          obtain ⟨_,_,took,rfl,_⟩ := first
          unfold take at took
          split at took
          all_goals
            simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq,
              Prod.mk.injEq,Prod.exists] at took
            first
            | obtain ⟨_,_,_,live,_,_,_,_,rfl,_⟩ := took; exact live
            | obtain ⟨_,_,_,_,_,live,_,_,_,_,rfl,_⟩ := took; exact live
      intro v inside
      rcases List.mem_cons.mp inside with rfl | inside
      · exact live
      · exact all v inside

theorem readBelow (p : Program) (f : Func) {o : Operand} (read : readOperand s o = some (v,t)) : Below t s :=
  (readMoves (p := p) (f := f) (ρ := fun _ => .unit) (σ := ⟨[],[],[]⟩) (fun l a at' => by simp at at') read).2

/-- The numbers of the exclusive parameters. -/
theorem exclusiveMem {l : Nat} : exclusive f l = true ↔ l ∈ Calls.mutsOf f := by
  rw [Calls.paramsMem]
  simp only [exclusive,Option.any_eq_true,decide_eq_true_eq,Nat.zero_add]
  constructor
  · rintro ⟨q,at',mode⟩; exact ⟨l,q,at',mode,rfl⟩
  · rintro ⟨i,q,at',mode,rfl⟩; exact ⟨q,at',mode⟩

/-- The values that a return gives back are those in the slots of the
    exclusive parameters, and they are complete. -/
theorem collected {views : List Nat} {back : Calls.Targets} {outs : List (Option Place × Value)} (keys : (back.map (·.1)).Nodup)
    (got : Calls.collect views back t = some (outs,u)) :
    outs = back.map (fun x => (x.2,slot t x.1)) ∧ ∀ x ∈ back, (slot t x.1).live = true := by
  induction back generalizing t outs with
  | nil => simp only [Calls.collect,Option.some.injEq,Prod.mk.injEq] at got; rw [← got.1]; simp
  | cons b back ih =>
    obtain ⟨k,q⟩ := b
    simp only [List.map_cons,List.nodup_cons] at keys
    simp only [Calls.collect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq,
      Prod.exists] at got
    obtain ⟨_,_,v,t',took,vs,w,rest,rfl,rfl⟩ := got
    have flat : Full.partly ⟨k,[]⟩ false = false := rfl
    simp only [take,flat,Bool.false_eq_true,if_false,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at took
    obtain ⟨root,path,x,found,_,live,z,write,w',put,rfl,rfl⟩ := took
    obtain ⟨at',rfl⟩ : t.locals[k]? = some root ∧ x = root := by
      cases at' : t.locals[k]? with
      | none => simp [locate,at'] at found
      | some y =>
        simp [locate,at',resolve,get] at found
        obtain ⟨rfl,_,rfl⟩ := found
        exact ⟨rfl,rfl⟩
    have here : slot t k = x := by simp [slot,at']
    obtain ⟨eq,all⟩ := ih keys.2 rest
    have others : ∀ x ∈ back, slot w' x.1 = slot t x.1 := fun x inside => by
      have ne : x.1 ≠ k := fun eq => keys.1 (eq ▸ List.mem_map_of_mem inside)
      simp only [slot,Static.slotNe put ne]
    refine ⟨?_,fun x inside => ?_⟩
    · rw [eq,List.map_cons,here]
      exact congrArg _ (List.map_congr_left fun x inside => by rw [others x inside])
    · rcases List.mem_cons.mp inside with rfl | inside
      · rw [here]; exact live
      · rw [← others x inside]; exact all x inside

/-- Complete parameters have their types. -/
theorem Kept.complete (kept : Kept f t) (shape : typed p f s = true) (below : Below t s) : Complete p f t := by
  intro l d ex decl
  have live := kept l ex
  cases at' : t.locals[l]? with
  | none => simp [slot,at',Value.live,Value.every,filled,empty] at live
  | some v =>
    simp only [slot,at',Option.getD_some] at live ⊢
    exact Static.complete (slotHas shape (below l v at' (full live)) decl) live

/-! The step of one activation and the step of the stack. -/

theorem answerBad (bad : Calls.answer p S t v = .error e) : e = .invalid := by
  unfold Calls.answer at bad
  split at bad
  · contradiction
  · simp only [bindError,mustError,reqError,pureError,and_false,exists_false,or_false,Prod.exists] at bad
    rcases bad with ⟨_,rfl⟩ | ⟨_,_,⟨_,rfl⟩ | ⟨_,_,_,⟨_,rfl⟩ | ⟨_,_,_,rfl⟩⟩⟩ <;> rfl

/-- A language fault of the stack is one of its last activation. -/
theorem sameFault (quiet : Quiet k) (fn : p.fns[S.live.fid]? = some f)
    (bad : effectAt machine Calls.engine p h S k = .error e) (real : Static.Named e) :
    effect p f S.live.store k = .error e := by
  have no : e ≠ .invalid := real.1
  match k with
  | [] => cases bad; exact absurd rfl no
  | .loop l .top _::r | .loop l .body _::r => cases bad
  | .loop l .head _::r =>
    simp only [effectAt,Calls.engine,Calls.branch,bindError,reqError,pureError,and_false,exists_false,or_false] at bad
    rcases bad with ⟨_,rfl⟩ | ⟨_,_,bad⟩
    · exact absurd rfl no
    · exact bad
  | .block w::r =>
    simp only [effectAt] at bad
    simp only [effect,effectAt]
    cases found : machine.fetch w with
    | none => rw [found] at bad; cases bad
    | some pair =>
      obtain ⟨x,next⟩ := pair
      rw [found] at bad
      have still := quiet w r x next rfl found
      show Calls.inside f S.live.store x.kind = .error e
      have bad : Calls.perform p S x.kind = .error e := bad
      simp only [Calls.perform,bindError,mustError,mustOk,reqError,reqOk] at bad
      rcases bad with ⟨_,rfl⟩ | ⟨f',fn',⟨_,rfl⟩ | ⟨_,_,bad⟩⟩
      · exact absurd rfl no
      · exact absurd rfl no
      · rw [fn] at fn'; cases fn'
        cases kind : x.kind <;> rw [kind] at bad
        case Call dst callee args ghosts => exact absurd kind (still _ _ _ _)
        case Return arg =>
          cases arg <;> simp only [bindError,mustError,pureError,pureOk,mustOk,Prod.exists] at bad
          all_goals exfalso
          · rcases bad with bad | ⟨_,_,_,bad⟩
            · exact bad
            · exact no (answerBad bad)
          · rcases bad with ⟨_,rfl⟩ | ⟨_,_,_,bad⟩
            · exact no rfl
            · exact no (answerBad bad)
        all_goals
          simp only [bindError,pureError,and_false,exists_false,or_false] at bad
          exact bad

/-- Only a return has a result. -/
theorem noResult {i : StmtKind} {e : Full.Change} (no : ∀ arg, i ≠ .Return arg) (ran : Full.perform f s i = .ok e) :
    e.result = none := by
  cases i
  case Return arg => exact absurd rfl (no arg)
  case If =>
    simp only [Full.perform,Full.branch,bindOk,mustOk,Prod.exists] at ran
    obtain ⟨_,_,_,ran⟩ := ran
    split at ran <;> cases ran
    rfl
  case Let => simp only [Full.perform,bindOk,mustOk,pureOk,Prod.exists] at ran; obtain ⟨_,_,_,_,_,rfl⟩ := ran; rfl
  case Assign => simp only [Full.perform,bindOk,mustOk,pureOk,reqOk,Prod.exists] at ran; obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := ran; rfl
  case Drop => simp only [Full.perform,bindOk,mustOk,pureOk] at ran; obtain ⟨_,_,rfl⟩ := ran; rfl
  case Ghost => simp only [Full.perform,Except.ok.injEq] at ran; subst ran; rfl
  case VariantCheck => simp only [Full.perform,bindOk,mustOk,reqOk,pureOk] at ran; obtain ⟨_,_,_,_,_,_,rfl⟩ := ran; rfl
  case BoundsCheck =>
    simp only [Full.perform,bindOk,mustOk,reqOk] at ran
    obtain ⟨_,_,_,_,ran⟩ := ran
    split at ran <;> simp only [bindOk,mustOk,reqOk,pureOk,reduceCtorEq] at ran
    obtain ⟨_,_,_,_,_,_,rfl⟩ := ran; rfl
  case RangeCheck =>
    simp only [Full.perform,Full.measure,bindOk,mustOk,reqOk,Prod.exists] at ran
    obtain ⟨_,_,_,_,_,ran⟩ := ran
    split at ran <;> simp only [bindOk,mustOk,reqOk,Prod.exists,reduceCtorEq] at ran
    obtain ⟨_,_,_,ran⟩ := ran
    split at ran <;> simp only [bindOk,mustOk,reqOk,pureOk,reduceCtorEq] at ran
    obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := ran; rfl
  case Switch =>
    simp only [Full.perform,Full.select,bindOk,mustOk,pureOk,Prod.exists] at ran
    obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := ran; rfl
  all_goals simp only [Full.perform,Except.ok.injEq,reduceCtorEq] at ran
  all_goals subst ran; rfl
theorem noResult' {i : StmtKind} {e : Full.Change} (no : ∀ arg, i ≠ .Return arg) (ran : Calls.inside f s i = .ok e) :
    e.result = none := by
  cases i
  case Assign => simp only [Calls.inside,Calls.write,bindOk,mustOk,pureOk,reqOk,Prod.exists] at ran; obtain ⟨_,_,_,_,_,_,_,rfl⟩ := ran; rfl
  all_goals exact noResult (f := f) (s := s) no ran

/-- A step of the stack without a call changes its last activation as that one
    changes alone, or returns from it. -/
theorem sameStep (quiet : Quiet k) (fn : p.fns[S.live.fid]? = some f)
    (ok : effectAt machine Calls.engine p h S k = .ok d) :
    (∃ e, effect p f S.live.store k = .ok e ∧ d = Calls.lifted S e ∧ e.result = none) ∨
    ∃ w r x next arg v t, k = .block w::r ∧ machine.fetch w = some (x,next) ∧ x.kind = .Return arg ∧
      effect p f S.live.store k = .ok {data := t, result := some v} ∧ Calls.answer p S t v = .ok d ∧ Below t S.live.store := by
  match k with
  | [] => cases ok
  | .loop l .top _::r | .loop l .body _::r => cases ok; exact .inl ⟨_,rfl,rfl,rfl⟩
  | .loop l .head _::r =>
    simp only [effectAt,Calls.engine,Calls.branch,bindOk,pureOk] at ok
    obtain ⟨_,_,e,ran,rfl⟩ := ok
    exact .inl ⟨e,ran,rfl,noResult (f := f) (i := .If l.cond [] []) (by simp) ran⟩
  | .block w::r =>
    simp only [effectAt] at ok
    simp only [effect,effectAt]
    cases found : machine.fetch w with
    | none => rw [found] at ok; cases ok; exact .inl ⟨_,rfl,rfl,rfl⟩
    | some pair =>
      obtain ⟨x,next⟩ := pair
      rw [found] at ok
      have still := quiet w r x next rfl found
      have ok : Calls.perform p S x.kind = .ok d := ok
      simp only [Calls.perform,bindOk,mustOk,reqOk] at ok
      obtain ⟨f',fn',_,_,ok⟩ := ok
      rw [fn] at fn'; cases fn'
      show (∃ e, Calls.inside f S.live.store x.kind = .ok e ∧ _ ∧ _) ∨ _
      cases kind : x.kind <;> rw [kind] at ok
      case Call dst callee args ghosts => exact absurd kind (still _ _ _ _)
      case Return arg =>
        refine .inr ?_
        cases arg with
        | none =>
          simp only [bindOk,pureOk,Prod.exists] at ok
          obtain ⟨v,t,eq,ok⟩ := ok
          cases eq
          exact ⟨w,r,x,next,none,unit,S.live.store,rfl,found,kind,by show Calls.inside f S.live.store x.kind = _; rw [kind]; rfl,ok,.refl⟩
        | some o =>
          simp only [bindOk,mustOk,Prod.exists] at ok
          obtain ⟨v,t,read,ok⟩ := ok
          refine ⟨w,r,x,next,some o,v,t,rfl,found,kind,?_,ok,readBelow p f read⟩
          show Calls.inside f S.live.store x.kind = _
          rw [kind]
          simp only [Calls.inside,Full.perform,bindOk,mustOk,pureOk]
          exact ⟨(v,t),read,rfl⟩
      all_goals
        simp only [bindOk,pureOk] at ok
        obtain ⟨e,ran,rfl⟩ := ok
        exact .inl ⟨e,ran,rfl,noResult' (by simp) ran⟩

/-- What a call of a body does to the stack. -/
theorem callResult (fn : p.fns[i]? = some g) (body : g.body.isSome = true)
    (ok : Calls.perform p S (.Call dst (.Fn i) args' []) = .ok d) :
    0 < S.room ∧ ∃ vs looks back t, Calls.lend p (Calls.elems p g) S.live.store 0 g.params args' = some (vs,looks,back,t) ∧
      Calls.steady (Calls.elems p g) t vs looks = true ∧
      d = {data := ⟨⟨i,loaded g vs,looks.map (·.1),back,dst⟩,S.input,{S.live with store := t}::S.saved,S.room-1⟩} := by
  simp only [Calls.perform,bindOk,mustOk,reqOk,Calls.reach] at ok
  obtain ⟨_,_,_,_,g',fn',ok⟩ := ok
  rw [fn] at fn'; cases fn'
  cases is : Calls.opOf g with
  | some op => rw [Calls.opBody is] at body; cases body
  | none =>
    rw [is] at ok
    simp only [Calls.output,Calls.readTarget,body,Bool.true_or,if_true,Bool.false_eq_true,if_false] at ok
    simp only [Calls.call,bindOk,mustOk,reqOk,pureOk,Prod.exists,decide_eq_true_eq] at ok
    obtain ⟨g',fn',_,_,vs,looks,back,t,given,_,firm,_,room,rfl⟩ := ok
    rw [fn] at fn'; cases fn'
    exact ⟨room,vs,looks,back,t,given,firm,rfl⟩

theorem callBad (fn : p.fns[i]? = some g) (body : g.body.isSome = true)
    (bad : Calls.perform p S (.Call dst (.Fn i) args' ghosts) = .error e) : ¬Static.Named e := by
  intro real
  simp only [Calls.perform,bindError,mustError,mustOk,reqError,reqOk,Calls.reach] at bad
  rcases bad with ⟨_,rfl⟩ | ⟨_,_,⟨_,rfl⟩ | ⟨_,_,⟨_,rfl⟩ | ⟨g',fn',bad⟩⟩⟩
  · exact real.1 rfl
  · exact real.1 rfl
  · exact real.1 rfl
  rw [fn] at fn'; cases fn'
  cases is : Calls.opOf g with
  | some op => rw [Calls.opBody is] at body; cases body
  | none =>
    rw [is] at bad
    simp only [Calls.output,Calls.readTarget,body,Bool.true_or,if_true,Bool.false_eq_true,if_false] at bad
    simp only [Calls.call,bindError,mustError,mustOk,reqError,reqOk,pureError,and_false,exists_false,or_false,Prod.exists] at bad
    rcases bad with ⟨_,rfl⟩ | ⟨_,_,⟨_,rfl⟩ | ⟨_,_,⟨_,rfl⟩ | ⟨_,_,_,_,_,⟨_,rfl⟩ | ⟨_,_,_,rfl⟩⟩⟩⟩
    · exact real.1 rfl
    · exact real.1 rfl
    · exact real.1 rfl
    · exact real.1 rfl
    · exact real.2.2 rfl

/-! The lengths of slices. -/

/-- A step of one activation of an accepted function keeps them. -/
theorem stepFixed (inv : Calls.Inv rule p M c S) (fn : p.fns[S.live.fid]? = some f) {e : Full.Change}
    (ran : effect p f S.live.store c.live.stack = .ok e) : Calls.Fixed p f S.live.store e.data := by
  obtain ⟨_,⟨f',st,here,_,_,_,ok⟩,_⟩ := inv.both
  have eq := here.fn
  rw [fn] at eq; cases eq
  match top : c.live.stack with
  | [] => rw [top] at ok; exact ok.elim
  | .loop l .top _::k | .loop l .body _::k => rw [top] at ran; cases ran; exact fun _ _ _ _ => .refl
  | .loop l .head _::k =>
    rw [top] at ran
    have ran : Full.branch S.live.store l.cond = .ok e := ran
    simp only [Full.branch,bindOk,mustOk] at ran
    obtain ⟨_,read,ran⟩ := ran
    split at ran <;> try contradiction
    cases ran
    exact fun _ _ _ _ => Calls.operandStays read
  | .block w::k =>
    rw [top] at ok ran
    simp only [effect,effectAt] at ran
    have view := machine.current w
    cases found : machine.fetch w with
    | none => rw [found] at ran; cases ran; exact fun _ _ _ _ => .refl
    | some pair =>
      obtain ⟨x,next⟩ := pair
      rw [found] at view ran
      have code : machine.rest w = x :: machine.rest next := by
        cases h : machine.rest w <;> simp_all [uncons]
      have go : Calls.Flows rule p f (x :: machine.rest next) st (Calls.dest rule p f k) := by rw [← code]; exact ok
      obtain ⟨o,ok,_⟩ := Calls.splitBlock go
      obtain ⟨kind,site,span⟩ := x
      simp only [Calls.stmt,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,ok⟩ := ok
      exact Calls.insideFixed ok ran

theorem restoreSame {views views' : List Nat} {outs : List (Option Place × Value)} (one : Calls.restore views outs s = some t)
    (two : Calls.restore views' outs s = some u) : t = u := by
  induction outs generalizing s with
  | nil => simp only [Calls.restore,Option.some.injEq] at one two; rw [← one,two]
  | cons x outs ih =>
    obtain ⟨dst,v⟩ := x
    cases dst with
    | none =>
      simp only [Calls.restore,Option.bind_eq_bind,Option.bind_eq_some_iff] at one two
      obtain ⟨_,_,one⟩ := one
      obtain ⟨_,_,two⟩ := two
      exact ih one two
    | some q =>
    simp only [Calls.restore,Option.bind_eq_bind,Option.bind_eq_some_iff] at one two
    obtain ⟨_,_,w,put,one⟩ := one
    obtain ⟨_,_,w',put',two⟩ := two
    rw [put] at put'; cases put'
    exact ih one two

/-- A call that comes back keeps those of the caller, if the callee kept those
    of its exclusive slices. -/
theorem backFixed {up : Calls.Act} {ks : List (Frame Window)} {as : List Calls.Act} {k' : Frame Window} (inv : Calls.Inv rule p M c S)
    (frames : c.saved = k'::ks) (saved : S.saved = up::as) (upper : p.fns[up.fid]? = some f) (fn : p.fns[S.live.fid]? = some g)
    (first : S.live.store = loaded g vs) (count : vs.length = g.params.length) (live : ∀ v ∈ vs, v.live = true)
    {r : Store} (value : Static.Has p false g.ret v) (complete : Complete p g r) (spans : Spans p g vs r)
    (given : Delivered S.live.back up.store r S.live.dst v u) : Calls.Fixed p f up.store u := by
  obtain ⟨L,⟨g',_,here,_,_,long,_⟩,below⟩ := inv.both
  have eq := here.fn
  rw [fn] at eq; cases eq
  rw [frames,saved] at below
  obtain ⟨_,⟨f',g',_,here',_,fn',waits,_⟩,_⟩ := below
  have eq := here'.fn
  rw [upper] at eq; cases eq
  rw [fn] at fn'; cases fn'
  obtain ⟨views,w,put,deliver⟩ := given
  obtain ⟨w',put',_,fixed⟩ := waits (S.live.back.map fun x => (x.2,slot r x.1)) v ⟨by simp,fun j k q x d at1 at2 decl => by
    simp only [List.getElem?_map,at1,Option.map_some,Option.some.injEq,Prod.mk.injEq] at at2
    obtain ⟨_,rfl⟩ := at2
    have ex : exclusive g k = true := exclusiveMem.mpr (by rw [← here.back]; exact List.mem_map.mpr ⟨_,List.mem_of_getElem? at1,rfl⟩)
    refine ⟨complete k d ex decl,fun slice => ?_⟩
    have low : k < vs.length := by
      obtain ⟨_,at',_⟩ := (Option.any_eq_true ..).mp ex
      rw [count]; exact (List.getElem?_eq_some_iff.mp at').choose
    have there := List.getElem?_eq_getElem low
    rw [spans k _ d ex there decl slice]
    refine (long k d _ decl slice (by rw [first]; simp only [loaded]; rw [List.getElem?_append_left low]; exact there)).resolve_left fun hole => ?_
    exact full (live _ (List.getElem_mem low)) hole⟩ value
  simp only [Calls.resume,Option.bind_eq_bind,Option.bind_eq_some_iff] at put'
  obtain ⟨z,again,put'⟩ := put'
  cases restoreSame put again
  have same : u.locals = w'.locals := by
    cases to : S.live.dst with
    | none =>
      simp only [to] at deliver put'
      simp only [Calls.result,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at put'
      obtain ⟨_,_,rfl⟩ := put'
      exact deliver
    | some l =>
      simp only [to] at deliver put'
      simp only [Calls.result,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at put'
      obtain ⟨_,_,put'⟩ := put'
      obtain ⟨z,stored,eq⟩ := deliver
      rw [(assignSlot put').2] at stored; cases stored
      exact eq
  exact fun l d decl slice v at' => fixed l d decl slice v (by rw [← same]; exact at')

/-- Those of the exclusive parameters are the ones of the arguments. -/
theorem spansOf (long : Calls.Sized p f (Calls.sizes args) t) (kept : Kept f t) : Spans p f args t := by
  intro k v d ex here decl slice
  have live := kept k ex
  cases at' : t.locals[k]? with
  | none => simp [slot,at',Value.live,Value.every,filled,empty] at live
  | some x =>
    simp only [slot,at',Option.getD_some] at live ⊢
    rcases long k d x decl slice at' with hole | len
    · exact (full live hole).elim
    · rw [len]; simp [Calls.sizes,here]

/-! The run of a stack. -/

/-- The result of a run that stops only for lack of fuel, steps or room for a
    call. -/
def Ends (Q : Store → Value → Prop) : Calls.Result → Prop
  | .success out => Q out.memory.live.store out.value
  | .rejected why _ _ => why = .limit

theorem endsBefore {z : Calls.Result} (fine : Ends Q0 z) : Ends Q0 (Outcome.before d z) := by
  cases z <;> exact fine

/-- A rule for the arguments of calls that leaves nothing to prove. -/
abbrev Lawful (rule : Calls.Rule) : Prop := Calls.Lends rule fun _ _ _ _ _ => True

section
variable (rule) (p) (h) (b) (M) (Q0)

abbrev onward (n : Nat) (c : Config Window) (S : Calls.State) : Calls.Result := drive machine Calls.engine p h b n c S

/-- The stack is in the static invariant and as high as the control stack. -/
def Sane (c : Config Window) (S : Calls.State) : Prop := Calls.Inv rule p M c S ∧ Calls.Synced b c S

/-- What the activations below still do with a value that the last one
    returns, and with the store that it leaves. The run has less than `n`
    steps of fuel left at that time. -/
def Resumes (g : Func) (n : Nat) (Q : Store → Value → Prop) : List (Frame Window) → List Calls.Act → Calls.Targets → Option Nat → Prop
  | [],[],_,_ => ∀ r v, Static.Has p false g.ret v → Complete p g r → Q r v → Q0 r v
  | k::ks,a::as,back,dst => ∀ m, m < n → ∀ r v, Static.Has p false g.ret v → Complete p g r → Q r v → ∀ c S, c.live.stack = k.stack →
      c.saved = ks → S.saved = as → S.live.fid = a.fid → S.live.dst = a.dst → S.live.back = a.back →
      Delivered back a.store r dst v S.live.store → Sane rule p b M c S → Ends Q0 (onward p h b m c S)
  | _,_,_,_ => False

/-- With `n` steps of fuel, a call of any function from arguments that satisfy
    its precondition ends as `Q0` says, if the activations below do so for
    every value that satisfies its postcondition. -/
def Correct (n : Nat) : Prop := ∀ (i : Nat) g code vs c S, p.fns[i]? = some g → g.body = some code →
  c.live.stack = [.block (machine.start code)] → S.live.store = loaded g vs → S.live.fid = i → Suits p g vs → Requires p g vs →
  Sane rule p b M c S → Resumes rule p h Q0 b M g n (fun r v => Spans p g vs r ∧ Promises p g vs r v) c.saved S.saved S.live.back S.live.dst → Ends Q0 (onward p h b n c S)
end

theorem Resumes.less {ks : List (Frame Window)} {as : List Calls.Act} {back : Calls.Targets}
    (rest : Resumes rule p h Q0 b M g n Q ks as back dst) (le : m ≤ n) : Resumes rule p h Q0 b M g m Q ks as back dst := by
  cases ks <;> cases as <;> try exact rest
  exact fun j lt => rest j (by omega)

theorem actTyped (shape : Calls.shape p S = true) (fn : p.fns[S.live.fid]? = some f) : typed p f S.live.store = true := by
  have := List.all_eq_true.mp shape S.live (by simp [Calls.State.acts])
  simpa only [fn] using this

theorem bottom (both : Calls.Synced b c S) (alone : S.saved = []) : c.saved = [] :=
  List.length_eq_zero_iff.mp (by rw [both.1,alone]; rfl)

theorem fin (ok : Calls.finish p S v = true) (fn : p.fns[S.live.fid]? = some f) : S.saved = [] ∧ Static.Has p false f.ret v ∧
    ∀ x ∈ S.live.back, (slot S.live.store x.1).live = true := by
  simp only [Calls.finish,Bool.and_eq_true,List.isEmpty_iff,fn] at ok
  refine ⟨ok.1.1.1,Static.fitsHas ok.2.1,fun x inside => ?_⟩
  have := List.all_eq_true.mp ok.2.2 x inside
  simp only [Calls.intact,Option.any_eq_true,Bool.and_eq_true] at this
  obtain ⟨v,at',live,_⟩ := this
  simpa [slot,at'] using live

theorem ticking (room : spent machine b c = false) (top : c.live.stack = .block w::k) (found : machine.fetch w = some (x,next)) :
    c.ticks < b.steps := by
  simp only [spent,top,found,Option.isSome_some,Bool.true_and,decide_eq_false_iff_not] at room
  omega

theorem noOwe : Calls.Owes (fun _ _ _ _ _ => True) p c S := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; trivial

/-- A recognized console instruction in an accepted activation consumes
    exactly one step. Its event is defined, including the typed scalar read,
    and the caller's entire data stack is preserved. -/
theorem printed (law : Lawful rule) (all : ∀ (i : Nat) g, p.fns[i]? = some g → g.body.isSome = true → Calls.function rule p g = true)
    {site : Nat} {span : Span} {out : Calls.Output}
    (top : c.live.stack = .block w::k)
    (found : machine.fetch w = some (⟨.Call dst (.Fn i) args' ghosts,site,span⟩,next))
    (is : Calls.printSite p dst i args' ghosts = some out)
    (active : Sane rule p b M c S) (room : spent machine b c = false) (h : Func) :
    effectAt machine Calls.engine p h S c.live.stack = .ok {data := S} ∧
    (out.event S.live.store).isSome = true ∧
    step machine p b {} c = ⟨.next,.running,{c with live := {c.live with stack := .block next::k, waited := false}, ticks := c.ticks+1}⟩ ∧
    Sane rule p b M {c with live := {c.live with stack := .block next::k, waited := false}, ticks := c.ticks+1} S := by
  obtain ⟨inv,both⟩ := active
  have safe := Calls.advance law all inv both noOwe room (h := h)
  simp only [Calls.printSite,Option.bind_eq_some_iff] at is
  obtain ⟨g,fn,foundOut⟩ := is
  obtain ⟨body,native⟩ := Calls.outputBody foundOut
  have move : step machine p b {} c = ⟨.next,.running,
      {c with live := {c.live with stack := .block next::k, waited := false}, ticks := c.ticks+1}⟩ := by
    rw [Static.fetched' top found (ticking room top found) rfl]
    simp only [plan,invoke,fn,body]
    rfl
  have match' : effectAt machine Calls.engine p h S c.live.stack = Calls.perform p S (.Call dst (.Fn i) args' ghosts) := by
    simp only [effectAt,top,found]; rfl
  have impossible : effectAt machine Calls.engine p h S c.live.stack ≠ .error .invalid := by
    intro bad
    rw [bad] at safe
    rcases safe with known | ⟨bad,_⟩
    · exact known.1 rfl
    · cases bad
  have claim : effectAt machine Calls.engine p h S c.live.stack = .ok {data := S} ∧ (out.event S.live.store).isSome = true := by
    rw [match'] at impossible ⊢
    obtain ⟨_,⟨_,_,here,_⟩,_⟩ := inv.both
    cases quiet : ((Calls.touched (.Call dst (.Fn i) args' ghosts)).all fun l => !S.live.views.contains l) <;>
      cases event : (out.event S.live.store).isSome <;>
      simp only [Calls.perform,here.fn,Calls.reach,fn,must,Bind.bind,Except.bind,native,foundOut,require,
        Calls.emit,Pure.pure,Except.pure,quiet,event,Bool.false_eq_true,if_false,if_true] at impossible ⊢
    all_goals first | exact (impossible rfl).elim | constructor <;> trivial
  obtain ⟨eff,seen⟩ := claim
  rw [eff] at safe
  obtain ⟨shape,⟨go,_,inv'⟩ | ⟨_,_,bad,_⟩⟩ := safe
  · have synced := Calls.synced both ⟨eff,shape,go,rfl⟩
    simp only [move] at inv' synced
    exact ⟨eff,seen,move,inv',synced⟩
  · cases bad

/-- In an admitted activation a read always has an available destination.
    A successful response uses one tick and advances the oracle once. -/
theorem received (law : Lawful rule) (all : ∀ (i : Nat) g, p.fns[i]? = some g → g.body.isSome = true → Calls.function rule p g = true)
    {site l : Nat} {span : Span}
    (top : c.live.stack = .block w::k)
    (found : machine.fetch w = some (⟨.Call (some l) (.Fn i) [] [],site,span⟩,next))
    (is : Calls.readSite p (some l) i [] [] = true) (fn : p.fns[S.live.fid]? = some f)
    (active : Sane rule p b M c S) (room : spent machine b c = false) (h : Func) :
    ∃ t, S.live.store.replace l (Calls.byteValue (S.input 0)) = some t ∧ Calls.Fixed p f S.live.store t ∧
      effectAt machine Calls.engine p h S c.live.stack =
        .ok {data := {S with live := {S.live with store := t},input := Calls.nextInput S.input}} ∧
      step machine p b {} c = ⟨.next,.running,{c with live := {c.live with stack := .block next::k, waited := false}, ticks := c.ticks+1}⟩ ∧
      Sane rule p b M {c with live := {c.live with stack := .block next::k, waited := false}, ticks := c.ticks+1}
        {S with live := {S.live with store := t},input := Calls.nextInput S.input} := by
  obtain ⟨inv,both⟩ := active
  have safe := Calls.advance law all inv both noOwe room (h := h)
  obtain ⟨g,atg,target⟩ := (Option.any_eq_true ..).mp is
  obtain ⟨_,_,_,_,native,decl⟩ := Calls.readParts target
  obtain ⟨_,⟨f',st,here,_,models,_,ok⟩,_⟩ := inv.both
  have eq := here.fn
  rw [fn] at eq; cases eq
  rw [top] at ok
  have view := machine.current w
  rw [found] at view
  let x := Stmt.mk (.Call (some l) (.Fn i) [] []) site span
  have code : machine.rest w = x :: machine.rest next := by
    unfold x; cases h : machine.rest w <;> simp_all [uncons]
  have go : Calls.Flows rule p f (x :: machine.rest next) st (Calls.dest rule p f k) := by rw [← code]; exact ok
  obtain ⟨o,ok,_⟩ := Calls.splitBlock go
  have no : Calls.printSite p (some l) i [] [] = none := by simp [Calls.printSite,atg,Calls.output]
  simp only [x,Calls.stmt,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Calls.action,
    Option.map_eq_some_iff,Calls.atomic,no,is,if_true] at ok
  obtain ⟨_,quiet,u,del,_⟩ := ok
  split at del <;> try contradiction
  obtain ⟨t,done,stored,_,fixed⟩ := Calls.readChecked here models quiet del
  have move : step machine p b {} c = ⟨.next,.running,
      {c with live := {c.live with stack := .block next::k, waited := false}, ticks := c.ticks+1}⟩ := by
    rw [Static.fetched' top found (ticking room top found) rfl]
    simp only [plan,invoke,atg,(Calls.byteDeclParts decl).1]
    rfl
  have eff : effectAt machine Calls.engine p h S c.live.stack =
      .ok {data := {S with live := {S.live with store := t},input := Calls.nextInput S.input}} := by
    simp only [effectAt,top,found]
    change Calls.perform p S (.Call (some l) (.Fn i) [] []) = _
    rw [Calls.performCall here quiet]
    simp only [Calls.reach,atg,must,Bind.bind,Except.bind,native,Calls.output,Bool.or_true,Option.isSome_some,if_true,target,done]
  rw [eff] at safe
  obtain ⟨shape,⟨go,_,inv'⟩ | ⟨_,_,bad,_⟩⟩ := safe
  · have synced := Calls.synced both ⟨eff,shape,go,rfl⟩
    simp only [move] at inv' synced
    exact ⟨t,stored,fixed,eff,move,inv',synced⟩
  · cases bad

/-- One activation within a stack, as an instance of the logic. The fuel is at
    most `N`, and calls with less fuel are already correct. -/
def nested (law : Lawful rule) (all : ∀ (i : Nat) g, p.fns[i]? = some g → g.body.isSome = true → Calls.function rule p g = true)
    (args : List Value) (N : Nat) (ih : ∀ n < N, Correct rule p h Q0 b M n) : Logic p f Q where
  tot := false
  may _ := True
  low _ := True
  G n c s := n ≤ N → ∀ S, S.live.store = s → p.fns[S.live.fid]? = some f → Sane rule p b M c S → Calls.Sized p f (Calls.sizes args) s →
    Resumes rule p h Q0 b M f n (fun r v => Spans p f args r ∧ Q r v) c.saved S.saved S.live.back S.live.dst → Ends Q0 (onward p h b n c S)
  move := by
    intro n c s quiet sane next done le S eq fn ⟨inv,both⟩ long rest
    subst eq
    cases n with
    | zero => rfl
    | succ n =>
      show Ends Q0 (drive machine Calls.engine p h b (n+1) c S)
      rw [drive]
      dsimp only
      cases room : spent machine b c with
      | true => rfl
      | false =>
        have safe := Calls.advance law all inv both noOwe room (h := h)
        cases eff : effectAt machine Calls.engine p h S c.live.stack with
        | error e =>
          rw [eff] at safe
          rcases safe with known | ⟨rfl,_⟩
          · exact (sane e (sameFault quiet fn eff known) known).elim
          · rfl
        | ok d =>
          rw [eff] at safe
          obtain ⟨shape,safe⟩ := safe
          have shape' : Calls.engine.shape p h d.data = true := shape
          simp only [Bool.false_eq_true,if_false,shape',if_true]
          rcases sameStep quiet fn eff with ⟨e,ran,rfl,quiet'⟩ | ⟨w,r,x,next',arg,v,t,top,found,kind,ran,ans,below⟩
          · rcases safe with ⟨go,none,inv'⟩ | ⟨stop,v,some,ends,_⟩
            · obtain ⟨k',⟨c',stack,saved,_,step'⟩,more⟩ := next e ran none (actTyped shape fn)
              obtain ⟨_,state⟩ := step' b room
              have both' := Calls.synced both ⟨eff,shape',go,none⟩
              have state : (step machine p b (Calls.lifted S e).advice c).state = c' := state
              rw [state] at inv' both'
              have later := more n c' (by simp [Next]) stack (by omega) (Calls.lifted S e).data rfl fn ⟨inv',both'⟩
                (long.fixed (stepFixed inv fn ran))
                (by rw [saved]; exact rest.less (by omega))
              simp only [go,none,state]
              exact endsBefore later
            · have some : e.result = _ := some
              rw [quiet'] at some; cases some
          · -- The exclusive parameters are exactly the loans that go back.
            have keys : S.live.back.map (·.1) = Calls.mutsOf f := by
              obtain ⟨_,⟨f',_,here,_⟩,_⟩ := inv.both
              have eq := here.fn
              rw [fn] at eq; cases eq
              exact here.back
            have kept : (∀ x ∈ S.live.back, (slot t x.1).live = true) → Kept f t := fun all l ex => by
              rw [exclusiveMem,← keys] at ex
              obtain ⟨x,inside,rfl⟩ := List.mem_map.mp ex
              exact all x inside
            unfold Calls.answer at ans
            split at ans
            · rename_i alone
              cases ans
              rcases safe with ⟨_,none,_⟩ | ⟨stop,v',some,ends,_⟩
              · cases none
              · cases some
                have ends' : Calls.engine.finish p h {S with live := {S.live with store := t}} v = true := ends
                simp only [stop,ends',if_true]
                rw [alone,bottom both alone] at rest
                obtain ⟨_,value,all⟩ := fin (S := {S with live := {S.live with store := t}}) ends fn
                exact rest t v value ((kept all).complete (actTyped inv.shape fn) below)
                  ⟨spansOf (long.fixed (stepFixed inv fn ran)) (kept all),done _ v ran rfl (kept all)⟩
            · rename_i up others saved
              simp only [bindOk,mustOk,reqOk,pureOk,Prod.exists,Bool.and_eq_true] at ans
              obtain ⟨f',fn',outs,r',got,_,⟨_,fit⟩,u,put,rfl⟩ := ans
              rw [fn] at fn'; cases fn'
              rcases safe with ⟨go,_,inv'⟩ | ⟨_,_,some,_⟩
              rotate_left
              · cases some
              cases frames : c.saved with
              | nil => have := both.1; simp [frames,saved] at this
              | cons k' ks =>
                obtain ⟨rfl,all⟩ := collected (by rw [keys]; exact Calls.paramsNodup) got
                have post := And.intro (spansOf (long.fixed (stepFixed inv fn ran)) (kept all)) (done _ v ran rfl (kept all))
                have go' : step machine p b {} c = ⟨.ret,.running,⟨k',ks,c.ticks+1⟩⟩ := by
                  obtain ⟨kind',site,span⟩ := x
                  cases kind
                  rw [Static.fetched' (p := p) (b := b) (adv := {}) top found (ticking room top found) rfl]
                  simp only [plan,Bool.false_eq_true,if_false,act,frames,both.2.2.1]
                have both' := Calls.synced both ⟨eff,shape',go,rfl⟩
                rw [go'] at inv' both'
                rw [frames,saved] at rest
                have given : Delivered S.live.back up.store t S.live.dst v ({u with retired := r'.retired ++ u.retired} : Store) := by
                  simp only [Calls.resume,Option.bind_eq_bind,Option.bind_eq_some_iff] at put
                  obtain ⟨w',stored,put⟩ := put
                  refine ⟨up.views,w',stored,?_⟩
                  cases to : S.live.dst with
                  | none =>
                    simp only [to,Calls.result,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
                      Option.some.injEq] at put
                    obtain ⟨_,_,rfl⟩ := put
                    rfl
                  | some l =>
                    simp only [to,Calls.result,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at put
                    obtain ⟨_,_,put⟩ := put
                    exact ⟨u,(assignSlot put).2,rfl⟩
                have later := rest n (by omega) t v (Static.fitsHas fit) ((kept all).complete (actTyped inv.shape fn) below) post ⟨k',ks,c.ticks+1⟩
                  ⟨{up with store := {u with retired := r'.retired ++ u.retired}},S.input,others,S.room+1⟩ rfl rfl rfl rfl rfl rfl given ⟨inv',both'⟩
                simp only [go']
                exact endsBefore later
  print := by
    intro n c s w next k dst i site span args ghosts out top found is cont le S eq fn active long rest
    subst eq
    cases n with
    | zero => rfl
    | succ n =>
      show Ends Q0 (drive machine Calls.engine p h b (n+1) c S)
      rw [drive]
      dsimp only
      cases room' : spent machine b c with
      | true => rfl
      | false =>
        obtain ⟨eff,_,move,active'⟩ := printed law all top found is active room' h
        have shape : Calls.engine.shape p h S = true := active.1.shape
        simp only [eff,shape,move,Bool.false_eq_true,if_false,if_true]
        exact endsBefore (cont n _ (by simp [Next]) rfl (by omega) S rfl fn active' long (rest.less (by omega)))
  input := by
    intro n c s w next k l i site span top found is cont le S eq fn active long rest
    subst eq
    cases n with
    | zero => rfl
    | succ n =>
      show Ends Q0 (drive machine Calls.engine p h b (n+1) c S)
      rw [drive]
      dsimp only
      cases room' : spent machine b c with
      | true => rfl
      | false =>
        obtain ⟨t,stored,fixed,eff,move,active'⟩ := received law all top found is fn active room' h
        let T : Calls.State := {S with live := {S.live with store := t},input := Calls.nextInput S.input}
        have shape : Calls.engine.shape p h T = true := active'.1.shape
        have valid : typed p f t = true := actTyped (S := T) shape fn
        dsimp only [T] at shape
        simp only [eff,shape,move,Bool.false_eq_true,if_false,if_true]
        exact endsBefore (cont _ t (Calls.byteTyped p _) stored valid n _ (by simp [Next]) rfl
          (by omega) T rfl fn active' (long.fixed fixed) (rest.less (by omega)))
  call := by
    intro n c s w next k dst i site span g args top found fn' body _ cont le S eq fn ⟨inv,both⟩ long rest
    subst eq
    cases n with
    | zero => rfl
    | succ n =>
      show Ends Q0 (drive machine Calls.engine p h b (n+1) c S)
      rw [drive]
      dsimp only
      cases room : spent machine b c with
      | true => rfl
      | false =>
        have safe := Calls.advance law all inv both noOwe room (h := h)
        have same : effectAt machine Calls.engine p h S c.live.stack = Calls.perform p S (.Call dst (.Fn i) args []) := by
          simp only [effectAt,top,found]; rfl
        cases eff : effectAt machine Calls.engine p h S c.live.stack with
        | error e =>
          rw [eff] at safe
          rcases safe with known | ⟨rfl,_⟩
          · exact (callBad fn' body (same ▸ eff) known).elim
          · rfl
        | ok d =>
          obtain ⟨space,vs,looks,back,t,given,_,rfl⟩ := callResult fn' body (same ▸ eff)
          rw [eff] at safe
          obtain ⟨shape,safe⟩ := safe
          have shape' : Calls.engine.shape p h ⟨⟨i,loaded g vs,looks.map (·.1),back,dst⟩,S.input,{S.live with store := t}::S.saved,S.room-1⟩ = true := shape
          simp only [Bool.false_eq_true,if_false,shape',if_true]
          rcases safe with ⟨go,_,inv'⟩ | ⟨_,_,some,_⟩
          rotate_left
          · cases some
          obtain ⟨code,body'⟩ := Option.isSome_iff_exists.mp body
          have go' : step machine p b {} c = ⟨.call,.running,⟨Raw.start machine i code false,
              {c.live with stack := .block next::k, waited := false}::c.saved,c.ticks+1⟩⟩ := by
            have low : ¬ c.saved.length + 1 ≥ b.depth := by
              have := both.1; have := both.2.1; simp only [Calls.State.depth] at this; omega
            rw [Static.fetched' (p := p) (b := b) (adv := {}) top found (ticking room top found) rfl,Calls.planCall rfl fn' body']
            simp only [act,low,if_false]
            rfl
          have both' := Calls.synced both ⟨eff,shape',go,rfl⟩
          rw [go'] at inv' both'
          obtain ⟨pre,_,on⟩ := cont vs looks back t given
          obtain ⟨count,live⟩ := lentLive given
          have given' := given
          have good : Suits p g vs := by
            refine ⟨count,fun j v d here decl => ?_,live⟩
            have held := actTyped (S := ⟨⟨i,loaded g vs,looks.map (·.1),back,dst⟩,S.input,{S.live with store := t}::S.saved,S.room-1⟩) shape fn'
            refine Static.complete (slotHas held ?_ decl) (live v (List.mem_of_getElem? here))
            show (vs ++ _)[j]? = some v
            rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).choose]
            exact here
          have later := ih n (by omega) i g code vs _ _ fn' body' rfl rfl rfl good pre ⟨inv',both'⟩ (by
            intro m lt r v value complete ⟨spans,post⟩ c2 S2 stack saved saved' fid' dst' back' given sane'
            have back := backFixed (up := {S.live with store := t}) inv' rfl rfl fn fn' rfl count live value complete spans given
            exact on v r S2.live.store value complete spans post given (actTyped sane'.1.shape (by rw [fid']; exact fn)) m c2 (by simp [Next]; omega)
              stack (by omega) S2 rfl (by rw [fid']; exact fn) sane'
              (long.fixed fun l d decl slice => (Calls.lentStays given').trans (back l d decl slice)) (by rw [saved,saved',dst',back']; exact rest.less (by omega)))
          simp only [go']
          exact endsBefore later

/-! The theorems. -/

/-- Every function with a body has obligations, and all but those of
    termination are valid. -/
def Proved (p : Program) : Prop := ∀ (i : Nat) f, p.fns[i]? = some f → f.body.isSome = true →
  ∃ gs, goals p f = some gs ∧ ∀ o ∈ gs, o.cls ≠ .termination → o.Valid p

/-- The slices of the arguments have their own lengths, and every other slot is
    empty. -/
theorem loadedSized : Calls.Sized p f (Calls.sizes args) (loaded f args) := by
  intro l d v _ _ at'
  rcases Static.padded at' with here | ⟨_,rfl⟩
  · exact .inr (by simp [Calls.sizes,here])
  · exact .inl rfl

theorem correct (law : Lawful rule) (accepted : Calls.accepts rule p = true) (proved : Proved p) (n : Nat) : Correct rule p h Q0 b M n := by
  induction n using Nat.strongRecOn with
  | ind N ih =>
    intro i g code vs c S fn body top store fid good pre sane rest
    obtain ⟨gs,made,valid⟩ := proved i g fn (by simp [body])
    have fn' : p.fns[S.live.fid]? = some g := by rw [fid]; exact fn
    exact runs (nested law (Calls.checkedAll accepted) vs N ih) made body
      (fun o inside kind => valid o inside (by simpa [nested] using kind)) (by simp [nested]) good pre (fun _ _ h => h)
      (fun _ _ => trivial) (fun _ _ => trivial)
      (actTyped sane.1.shape fn') (by rw [store]; rfl) c top (Nat.le_refl _) S rfl fn' sane (by rw [store]; exact loadedSized) rest

/-- Safety with calls. A call returns a value that satisfies the
    postconditions of its function, or runs out of its depth, its steps or its
    evaluation fuel. -/
theorem safeCalls {code : Block} (law : Lawful rule) (accepted : Calls.accepts rule p = true) (proved : Proved p) (index : p.fns[fid]? = some f)
    (body : f.body = some code) (good : Static.Admissible p f args) (pre : Requires p f args)
    (input : Calls.Oracle := Calls.noInput) :
    Ends (Promises p f args) (Calls.enter p fid args b n input) := by
  rcases Nat.eq_zero_or_pos b.depth with zero | depth
  · simp [Calls.enter,zero,Ends]
  · have fine := Calls.checkedAll accepted fid f index (by simp [body])
    obtain ⟨m,begins⟩ := Calls.begun fine index body good depth
    have eq := Calls.ready fine good
    rw [begins.2.2.2.2] at eq; cases eq
    rw [Calls.starts begins]
    exact correct law accepted proved n fid f code args _ _ index body rfl rfl rfl (suits good) pre
      ⟨Calls.entered fine begins input,Calls.bootSynced begins.1 begins.2.2.1⟩ fun _ _ _ _ h => h.2

/-- The same from package bytes, with what every return guarantees. -/
theorem fromBytesStack {code : Block} (read : decode bytes = some p) (law : Lawful rule) (accepted : Calls.accepts rule p = true) (proved : Proved p)
    (index : p.fns[fid]? = some f) (body : f.body = some code) (good : Static.Admissible p f args) (pre : Requires p f args)
    (input : Calls.Oracle := Calls.noInput) :
    (∃ out, Calls.entry bytes fid args b n input = .success out ∧ Promises p f args out.memory.live.store out.value ∧ Calls.Ensures p fid args b n out input) ∨
      ∃ i ticks, Calls.entry bytes fid args b n input = .rejected .limit i ticks := by
  have same : Calls.entry bytes fid args b n input = Calls.enter p fid args b n input := by simp [Calls.entry,read]
  have all := safeCalls (b := b) (n := n) law accepted proved index body good pre input
  cases result : Calls.enter p fid args b n input with
  | rejected why i ticks =>
    rw [result] at all
    have all : why = .limit := all
    subst all
    exact .inr ⟨i,ticks,by rw [same,result]⟩
  | success out =>
    rw [result] at all
    exact .inl ⟨out,by rw [same,result],all,Calls.ensured result⟩

#print axioms correct
#print axioms safeCalls
#print axioms fromBytesStack
end Makoto.S1.Raw.Full.Goal
