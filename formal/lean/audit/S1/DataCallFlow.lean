import DataCallStep

/-! Control flow with a stack of activations. Every saved activation waits
    in a state that its own continuation accepts. One step of a checked
    configuration ends in a checked configuration, in a correct return, in a
    language fault, or at the depth limit. -/
namespace Makoto.S1.Raw.Full.Calls
open Schema Static
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable (r : Rule) (p : Program) (f : Func)

def Flows (code : Block) (st : St) (D : Dest) : Prop := ∃ o, block r p f code st = some o ∧ Fine p f o D

/-- `inv` is an invariant at the top of the loop. -/
def Again (l : Loop) (D : Dest) (inv : St) : Prop :=
  ∃ z, round p f (block r p f l.head) l.cond (block r p f l.body) inv = some z ∧
    (∀ e ∈ z.back, Sub p f e inv) ∧ (∀ e ∈ z.leave, Meets p f e D.next) ∧
    ∀ x ∈ z.outs, Meets p f x.2.2 (D.exit x.1 x.2.1)

def reenter (l : Loop) (D : Dest) (e : St) : Prop := Meets p f e (Again r p f l D)

def within (l : Loop) (D : Dest) : Dest where
  next := reenter r p f l D
  exit leave d := match d with
    | 0 => if leave then D.next else reenter r p f l D
    | d+1 => D.exit leave d

def dest : Spine Window → Dest
  | [] => ⟨fun _ => False,fun _ _ _ => False⟩
  | .block c::k => ⟨fun st => Flows r p f (machine.rest c) st (dest k),(dest k).exit⟩
  | .loop l .head _::k =>
    { next := fun a => ∃ u, operand p f a l.cond = some (.Bool,u) ∧ Meets p f u (dest k).next ∧
        Flows r p f l.body u (within r p f l (dest k))
      exit := fun leave d => match d with
        | 0 => fun _ => False
        | d+1 => (dest k).exit leave d }
  | .loop l _ _::k => within r p f l (dest k)

variable {r p f} {st u a e : St} {s t : State} {D : Dest} {P : St → Prop} {k : Spine Window} {l : Loop}

theorem unwound {leave : Bool} {d : Nat} (ok : (dest r p f k).exit leave d e) :
    ∃ out, unwind leave d k = .ok out ∧ Meets p f e (dest r p f out).next := by
  induction k generalizing d with
  | nil => exact ok.elim
  | cons x k ih =>
    cases x with
    | block c => simpa [unwind] using ih ok
    | loop l q first =>
      cases d with
      | succ d => cases q <;> simpa [unwind] using ih ok
      | zero =>
        cases q
        case head => exact ok.elim
        all_goals
          cases leave
          · exact ⟨.loop l .top false::k,rfl,.self ok⟩
          · exact ⟨k,rfl,.self ok⟩

/-- The head of a loop runs from its invariant. -/
theorem looped (ok : Again r p f l (dest r p f k) e) {first : Bool} :
    Flows r p f l.head e (dest r p f (.loop l .head first::k)) := by
  have whole := ok
  obtain ⟨z,pass,back,leave,outs⟩ := ok
  simp only [round,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded] at pass
  obtain ⟨h,head,_,deep,pass⟩ := pass
  refine ⟨h,head,?_⟩
  have exits : ∀ x ∈ h.exits, (∀ b d e, (b,d,e) ∈ outer h.exits → Meets p f e ((dest r p f k).exit b d)) →
      Meets p f x.2.2 ((dest r p f (.loop l .head first::k)).exit x.1 x.2.1) := by
    rintro ⟨b,d,e⟩ inside out
    cases d with
    | zero => simpa using List.all_eq_true.mp deep _ inside
    | succ d => exact out b d e (List.mem_filterMap.mpr ⟨_,inside,rfl⟩)
  split at pass
  · rename_i a next
    simp only [Option.bind_eq_some_iff,guarded,Option.pure_def,Option.some.injEq,Prod.exists] at pass
    obtain ⟨t,u,cond,_,rfl,b,body,rfl⟩ := pass
    refine ⟨?_,fun x inside => exits x inside fun b d e o => outs (b,d,e) (List.mem_append.mpr (.inl o))⟩
    intro e eq
    rw [next] at eq; cases eq
    refine .self ⟨u,cond,leave u (by simp),b,body,?_,?_⟩
    · intro e eq
      exact .self ⟨_,back e (by simp [eq]),whole⟩
    · rintro ⟨b',d,e⟩ inside
      cases d with
      | succ d => exact outs (b',d,e) (List.mem_append.mpr (.inr (List.mem_filterMap.mpr ⟨_,inside,rfl⟩)))
      | zero =>
        cases b'
        · exact .self ⟨_,back e (List.mem_append.mpr (.inr (ofHere inside))),whole⟩
        · exact leave e (List.mem_cons_of_mem _ (ofHere inside))
  · rename_i next
    simp only [Option.pure_def,Option.some.injEq] at pass
    subst pass
    exact ⟨fun e eq => (next e eq).elim,
      fun x inside => exits x inside fun b d e o => outs (b,d,e) o⟩

theorem splitBlock {x : Stmt} {xs : Block} (ok : Flows r p f (x::xs) st D) :
    ∃ a, stmt r p f x st = some a ∧ Fine p f a ⟨fun e => Flows r p f xs e D,D.exit⟩ := by
  obtain ⟨o,ok,next,exits⟩ := ok
  simp only [block,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨a,one,ok⟩ := ok
  refine ⟨a,one,?_⟩
  split at ok
  · rename_i eq
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,rfl⟩ := ok
    exact ⟨fun e h => by rw [eq] at h; contradiction,exits⟩
  · rename_i u eq
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨b,rest,rfl⟩ := ok
    refine ⟨fun e h => ?_,fun x inside => exits x (List.mem_append.mpr (.inl inside))⟩
    rw [eq] at h; cases h
    exact .self ⟨b,rest,next,fun x inside => exits x (List.mem_append.mpr (.inr inside))⟩

/-! The stack. -/

variable {M : Nat → Nat}

/-- Each saved activation, with its control frame, accepts what the
    activation above it may return. `L` holds the sizes of the slices of the
    activation above, and `M` those of the bottom one. -/
def Stacked (r : Rule) (p : Program) (M : Nat → Nat) : List (Frame Window) → List Act → Nat → Targets → Option Nat → (Nat → Nat) → Prop
  | [],[],_,_,_,L => L = M
  | k::ks,a::as,fid,back,dst,L => ∃ L', (∃ f g st, Stands p f a ∧ function r p f = true ∧ p.fns[fid]? = some g ∧
      Waits p f g L a back dst st ∧ (dest r p f k.stack).next st ∧ typed p f a.store = true ∧ Sized p f L' a.store) ∧
      Stacked r p M ks as a.fid a.back a.dst L'
  | _,_,_,_,_,_ => False

structure Inv (r : Rule) (p : Program) (M : Nat → Nat) (c : Config Window) (s : State) : Prop where
  both : ∃ L, (∃ f st, Stands p f s.live ∧ function r p f = true ∧ Models p f st s.live.store ∧
      Sized p f L s.live.store ∧ (dest r p f c.live.stack).next st) ∧
    Stacked r p M c.saved s.saved s.live.fid s.live.back s.live.dst L

theorem stackedShape {ks : List (Frame Window)} {as : List Act} {fid : Nat} {back : Targets} {dst : Option Nat} {L : Nat → Nat}
    (below : Stacked r p M ks as fid back dst L) : ∀ x ∈ as, ∃ g, p.fns[x.fid]? = some g ∧ typed p g x.store = true := by
  induction as generalizing ks fid back dst L with
  | nil => simp
  | cons a as ih =>
    cases ks with
    | nil => exact below.elim
    | cons k ks =>
      obtain ⟨_,⟨f,_,_,here,_,_,_,_,held,_⟩,rest⟩ := below
      intro x inside
      rcases List.mem_cons.mp inside with rfl | inside
      · exact ⟨f,here.fn,held⟩
      · exact ih rest x inside

theorem Inv.shape {c : Config Window} (inv : Inv r p M c s) : shape p s = true := by
  obtain ⟨_,⟨f,st,here,good,m,_⟩,below⟩ := inv
  simp only [Calls.shape,State.acts,List.all_eq_true]
  intro x inside
  rcases List.mem_cons.mp inside with rfl | inside
  · rw [here.fn]; exact shaped (functionParts good).2.1 m
  · obtain ⟨g,fn,ok⟩ := stackedShape below x inside
    rw [fn]; exact ok

/-! One step. -/

variable {b : Budget} {c : Config Window} {d : Change} {needs : Program → Func → Func → Store → List Arg → Prop}

/-- A language fault, or a call without room. -/
def Held (s : State) (x : X Change) (P : Change → Prop) : Prop :=
  match x with
  | .ok d => P d
  | .error e => Named e ∨ (e = .limit ∧ s.room = 0)

def Ends (r : Rule) (p : Program) (M : Nat → Nat) (b : Budget) (c : Config Window) (d : Change) : Prop :=
  shape p d.data = true ∧
  (((step machine p b d.advice c).status = .running ∧ d.result = none ∧
      Inv r p M (step machine p b d.advice c).state d.data) ∨
    ((step machine p b d.advice c).status = .returned ∧ ∃ v, d.result = some v ∧ finish p d.data v = true ∧ Rows p M d.data))

/-- An effect inside the live activation, as an effect of the stack. -/
def lifted (s : State) (d : Full.Change) : Change := ⟨{s with live := {s.live with store := d.data}},d.advice,d.result⟩

theorem continues {L : Nat → Nat} (below : Stacked r p M c.saved s.saved s.live.fid s.live.back s.live.dst L)
    (here : Stands p f s.live) (good : function r p f = true)
    {k' : Spine Window} {n : Nat} {w : Bool} {d : Full.Change}
    (eq : (step machine p b d.advice c).status = .running ∧
      (step machine p b d.advice c).state = {c with live := {c.live with stack := k', waited := w}, ticks := n})
    (none : d.result = none) (m : Models p f u d.data) (long : Sized p f L d.data) (ok : Meets p f u (dest r p f k').next) :
    Ends r p M b c (lifted s d) := by
  obtain ⟨st,sub,ok⟩ := ok
  have next : Inv r p M (step machine p b d.advice c).state (lifted s d).data := by
    rw [eq.2]
    exact ⟨L,⟨f,st,⟨here.fn,here.views,here.back⟩,good,sub _ m,long,ok⟩,below⟩
  exact ⟨next.shape,.inl ⟨eq.1,none,next⟩⟩

/-- The effect of a statement that is neither a call nor a return. -/
theorem performed' {kind : StmtKind} (here : Stands p f s.live) (quiet : gentle f kind = true)
    (call : ∀ dst i args ghosts, kind ≠ .Call dst (.Fn i) args ghosts) (ret : ∀ arg, kind ≠ .Return arg)
    {Q : Full.Change → Prop} {R : Change → Prop} (safe : Safe (inside f s.live.store kind) Q)
    (more : ∀ d, inside f s.live.store kind = .ok d → Q d → R (lifted s d)) : Held s (perform p s kind) R := by
  have views : ((touched kind).all fun l => !s.live.views.contains l) = true := by
    simp only [gentle,Bool.and_eq_true] at quiet
    rw [here.views]; exact quiet.1
  have eq : perform p s kind = (inside f s.live.store kind).map (lifted s) := by
    simp only [perform,here.fn,must,views,require,if_true]
    cases kind
    case Call dst callee args ghosts => cases callee; exact absurd rfl (call _ _ _ _)
    case Return => exact absurd rfl (ret _)
    all_goals
      simp only [Bind.bind,Except.bind]
      generalize inside f s.live.store _ = x
      cases x <;> rfl
  rw [eq]
  cases run : inside f s.live.store kind with
  | error e => rw [run] at safe; exact .inl safe
  | ok d => rw [run] at safe; exact more d run safe

theorem quietViews {kind : StmtKind} (here : Stands p f s.live) (quiet : gentle f kind = true) :
    ((touched kind).all fun l => !s.live.views.contains l) = true := by
  simp only [gentle,Bool.and_eq_true] at quiet
  rw [here.views]; exact quiet.1

theorem performCall {dst : Option Nat} {i : Nat} {args : List Arg} {ghosts : List Spec} (here : Stands p f s.live)
    (quiet : gentle f (.Call dst (.Fn i) args ghosts) = true) :
    perform p s (.Call dst (.Fn i) args ghosts) = reach p s dst i args ghosts := by
  have views := quietViews here quiet
  simp only [perform,here.fn,must,views,require,if_true]
  rfl

/-- A checked return resumes the caller, or ends the run. -/
theorem returns {L : Nat → Nat} (below : Stacked r p M c.saved s.saved s.live.fid s.live.back s.live.dst L) (both : Synced b c s) (here : Stands p f s.live) (good : function r p f = true)
    (m : Models p f st s.live.store) (long : Sized p f L s.live.store) {w next : Window} {arg : Option Operand} {site : Nat} {span : Span}
    (top : c.live.stack = .block w::k) (found : machine.fetch w = some (⟨.Return arg,site,span⟩,next))
    (room : c.ticks < b.steps) (quiet : gentle f (.Return arg) = true) {o : Out}
    (ok : action r p f (.Return arg) st = some o) : Held s (perform p s (.Return arg)) (Ends r p M b c) := by
  have views := quietViews here quiet
  have value : ∃ v t e, perform p s (.Return arg) = answer p s t v ∧ Has p false f.ret v ∧ Models p f e t ∧
      Sized p f L t ∧ leave p f e = true := by
    match arg,ok with
    | none,ok =>
      simp only [action,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def] at ok
      obtain ⟨_,⟨unit',free⟩,_⟩ := ok
      refine ⟨unit,s.live.store,st,?_,by rw [unit']; exact .unit,m,long,free⟩
      simp only [perform,here.fn,must,views,require,if_true]
      rfl
    | some o',ok =>
      simp only [action,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,Prod.exists] at ok
      obtain ⟨t,u,read,_,⟨rfl,_,free⟩,_⟩ := ok
      obtain ⟨v,t,read,value,m⟩ := operandOk m read
      refine ⟨v,t,u,?_,value,m,long.fixed fun _ _ _ _ => operandStays read,free⟩
      simp only [perform,here.fn,must,views,require,if_true,read]
      rfl
  obtain ⟨v,t,e,eq,value,m,long,free⟩ := value
  rw [eq]
  obtain ⟨_,_,_,others⟩ := both
  have go := fetched' (p := p) (b := b) (adv := {}) top found room rfl
  cases saved : s.saved with
  | nil =>
    rw [saved] at below
    cases frames : c.saved with
    | cons => rw [frames] at below; exact below.elim
    | nil =>
      rw [frames] at below
      have same : L = M := below
      subst same
      obtain ⟨eq,fin,rows⟩ := ends saved here good m long free value
      rw [eq]
      refine ⟨?_,.inr ⟨?_,v,rfl,fin,rows⟩⟩
      · simp only [shape,State.acts,saved,List.all_cons,List.all_nil,Bool.and_true,here.fn]
        exact shaped (functionParts good).2.1 m
      · rw [go]; simp only [plan,Bool.false_eq_true,if_false,act,frames]
  | cons up rest =>
    rw [saved] at below
    cases frames : c.saved with
    | nil => rw [frames] at below; exact below.elim
    | cons k' ks =>
      rw [frames] at below others
      obtain ⟨L',⟨f',g,st',here',good',fn,waits,next',_,long'⟩,deeper⟩ := below
      rw [here.fn] at fn; cases fn
      obtain ⟨w',eq,m',fixed⟩ := answers saved here good m long free value waits
      rw [eq]
      have unlock : c.live.unlock = false := by assumption
      have move : step machine p b {} c = ⟨.ret,.running,⟨k',ks,c.ticks+1⟩⟩ := by
        rw [go]; simp only [plan,Bool.false_eq_true,if_false,act,frames,unlock]
      have inv' : Inv r p M (step machine p b {} c).state ⟨{up with store := w'},s.input,rest,s.room+1⟩ := by
        rw [move]
        exact ⟨L',⟨f',st',⟨here'.fn,here'.views,here'.back⟩,good',m',long'.fixed fixed,next'⟩,deeper⟩
      exact ⟨inv'.shape,.inl ⟨by rw [move],rfl,inv'⟩⟩

/-- A checked call pushes the callee in its start state. An operation returns
    at once. -/
theorem enters (law : Lends r needs) (all : ∀ (i : Nat) g, p.fns[i]? = some g → g.body.isSome = true → function r p g = true)
    {L : Nat → Nat} (below : Stacked r p M c.saved s.saved s.live.fid s.live.back s.live.dst L)
    (both : Synced b c s) (here : Stands p f s.live) (good : function r p f = true)
    (m : Models p f st s.live.store) (long : Sized p f L s.live.store) {w next : Window} {dst : Option Nat} {i : Nat} {args : List Arg}
    {ghosts : List Spec} {site : Nat} {span : Span}
    (top : c.live.stack = .block w::k) (found : machine.fetch w = some (⟨.Call dst (.Fn i) args ghosts,site,span⟩,next))
    (room : c.ticks < b.steps) (quiet : gentle f (.Call dst (.Fn i) args ghosts) = true)
    (ok : callee r p f st dst i args ghosts = some u) (fine : Meets p f u (dest r p f (.block next::k)).next)
    (side : ∀ g, p.fns[i]? = some g → needs p f g s.live.store args) :
    Held s (perform p s (.Call dst (.Fn i) args ghosts)) (Ends r p M b c) := by
  rw [performCall here quiet]
  obtain ⟨g,fn,which⟩ : ∃ g, p.fns[i]? = some g ∧ (g.body.isSome = true ∨ native p g = true) := by
    have ok := ok
    simp only [callee,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded] at ok
    obtain ⟨g,fn,_,⟨which,_⟩,_⟩ := ok
    exact ⟨g,fn,which⟩
  cases is : opOf g with
  | some op =>
    obtain ⟨w',eq,m',fixed⟩ := serves law (functionParts good).2.1 here m fn is ok quiet (side g fn)
    have go : reach p s dst i args ghosts = .ok (lifted s {data := w'}) := by
      simp only [reach,fn,must,Bind.bind,Except.bind,is,eq]; rfl
    rw [go]
    refine continues (d := {data := w'}) below here good (k' := .block next::k) (n := c.ticks+1) (w := false) ?_ rfl m'
      (long.fixed fixed) fine
    rw [fetched' top found room rfl]
    simp only [plan,invoke,fn,opBody is]
    exact ⟨rfl,rfl⟩
  | none =>
  have body : g.body.isSome = true := which.resolve_right fun nat => by
    obtain ⟨_,_,some,_⟩ := nativeParts nat
    rw [is] at some; cases some
  have go : reach p s dst i args ghosts = call p s dst i args ghosts := by
    simp only [reach,fn,must,Bind.bind,Except.bind,is,output,readTarget,body,Bool.true_or,if_true,Bool.false_eq_true,if_false]
  rw [go]
  obtain ⟨good',⟨bad,none⟩ | ⟨child,up,eq,free,here',index,m',here2,held,fixed,L',long',waits⟩⟩ :=
    calls law all (functionParts good).2.1 here m fn body ok quiet (side g fn)
  · rw [bad]; exact .inr ⟨rfl,none⟩
  rw [eq]
  obtain ⟨len,height,_,_⟩ := both
  obtain ⟨_,_,_,code,body,checked⟩ := functionParts good'
  have move : step machine p b {} c = ⟨.call,.running,⟨start machine i code false,
      {c.live with stack := .block next::k, waited := false}::c.saved,c.ticks+1⟩⟩ := by
    have low : ¬ c.saved.length + 1 ≥ b.depth := by simp only [State.depth] at height; omega
    rw [fetched' top found room rfl,planCall rfl fn body]
    simp only [act,low,if_false]
    rfl
  obtain ⟨st',sub,fine⟩ := fine
  have inv' : Inv r p M (step machine p b {} c).state ⟨child,s.input,up::s.saved,s.room-1⟩ := by
    rw [move]
    refine ⟨L',⟨g,begin g,here',good',m',long',?_⟩,L,⟨f,g,st',here2,good,by rw [index]; exact fn,?_,fine,held,long.fixed fixed⟩,?_⟩
    · show Flows r p g (machine.rest (machine.start code)) (begin g) _
      rw [machine.init]
      exact ⟨_,checked,by simp,by simp⟩
    · intro outs v one two
      obtain ⟨w,done,m,fixed⟩ := waits outs v one two
      exact ⟨w,done,sub w m,fixed⟩
    · have same : up.fid = s.live.fid ∧ up.back = s.live.back ∧ up.dst = s.live.dst := by
        have shape := eq
        simp only [call,bindOk,mustOk,reqOk,pureOk,Prod.exists] at shape
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,eq⟩ := shape
        simp only [Reply.mk.injEq,State.mk.injEq,List.cons.injEq,and_true,true_and] at eq
        obtain ⟨_,rfl,_⟩ := eq
        exact ⟨rfl,rfl,rfl⟩
      rw [same.1,same.2.1,same.2.2]
      exact below
  exact ⟨inv'.shape,.inl ⟨by rw [move],rfl,inv'⟩⟩

private theorem byteRootReady {j : Nat} (ok : byteRoot f st j = true) :
    st.ready ⟨j,[]⟩ = true ∧ ∃ d, f.locals[j]? = some d ∧
      row p d.ty = some (.Int .U8,byteExtent d.ty) ∧
      (∀ k, byteExtent d.ty = some k → k < 2^64) := by
  simp only [byteRoot,Bool.and_eq_true,Option.any_eq_true] at ok
  obtain ⟨ready,d,decl,_,ty⟩ := ok
  refine ⟨ready,d,decl,?_⟩
  cases h : d.ty <;> rw [h] at ty <;> simp [byteRootType] at ty
  · obtain ⟨rfl,small⟩ := ty
    exact ⟨rfl,by simpa [byteExtent]⟩
  · subst ty
    exact ⟨rfl,by simp [byteExtent]⟩

private theorem byteSpot {q : Place} (ok : readyBytes f st q = true) :
    st.ready q = true ∧ ∃ ty n, spot p f st q = some ty ∧
      row p ty = some (.Int .U8,n) ∧ (∀ k, n = some k → k < 2^64) := by
  unfold readyBytes at ok
  split at ok
  · obtain ⟨ready,d,decl,shape,bound⟩ := byteRootReady (p := p) ok
    exact ⟨ready,d.ty,_,by simp [spot,cut,Static.place,decl,follow],shape,bound⟩
  · rename_i j lo hi
    simp only [Bool.and_eq_true,Option.any_eq_true] at ok
    obtain ⟨⟨⟨⟨root,_⟩,_⟩,_⟩,d,decl,measured⟩ := ok
    obtain ⟨ready,d',decl',shape,_⟩ := byteRootReady (p := p) root
    rw [decl] at decl'
    cases decl'
    refine ⟨?_,.Slice (.Int .U8),none,?_,rfl,by simp⟩
    · simp only [St.ready,Bool.and_eq_true,List.all_eq_true,apart,covers,Bool.not_true,
        Bool.and_false,Bool.or_false] at ready
      exact (Bool.and_eq_true ..).mpr ⟨ready.1,List.all_eq_true.mpr fun h mem =>
        (Bool.or_eq_true ..).mpr (.inl (ready.2 h mem))⟩
    · simp at measured
      simp [spot,cut,Static.place,decl,follow,shape,St.proves,measured,guard]
  · contradiction

private theorem byteElements {vs : List Value}
    (typed : ∀ v ∈ vs, Has p false (.Int .U8) v) :
    ∃ xs : List Nat, vs = xs.map (fun b : Nat => number b .U8) ∧ ∀ b ∈ xs, b < 256 := by
  induction vs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons v vs ih =>
    obtain ⟨x,rfl,bound⟩ := isNumber (typed v (by simp))
    simp [Data.inRange,Data.bits,Data.signed] at bound
    obtain ⟨xs,eq,small⟩ := ih fun y h => typed y (by simp [h])
    refine ⟨x.toNat::xs,by simp [eq,Int.toNat_of_nonneg bound.1],?_⟩
    simp only [List.mem_cons]
    rintro b (rfl|h)
    · omega
    · exact small b h

/-- The observed bytes are the entire checked view in order, including
    when its endpoints coincide at runtime. -/
theorem byteEvent {s : Store} {q : Place} (m : Models p f st s) (ok : readyBytes f st q = true) :
    ∃ xs : List Nat, Full.view s q true = some (Constant.value xs) ∧
      (∀ b ∈ xs, b < 256) ∧ xs.length < 2^64 ∧ Output.event s (.bytes q) = some (.inl xs) := by
  obtain ⟨ready,ty,n,types,shape,bound⟩ := byteSpot (p := p) ok
  obtain ⟨d,w,win⟩ := windowed m types shape (readyReaches ready) fun _ _ _ _ atV go =>
    readyFull m ready atV go
  have live := intactRow m win.found ready
  obtain ⟨xs,same,bytes⟩ := byteElements (p := p) (vs := (w.elems.take w.hi).drop w.lo) fun x inside =>
    complete (win.inner x (List.mem_of_mem_take (List.mem_of_mem_drop inside))) (live x inside)
  have shown : Full.view s q true = some (Constant.value xs) := by
    have contents : w.value = Constant.value xs := by simp [Row.value,Constant.value,same]
    simp [Full.view,partly,win.found,contents,Constant.live,guard]
  have size : xs.length < 2^64 := by
    have high := (rowed win.found).2.2.2.2
    have len : xs.length = w.hi - w.lo := by
      simpa [Nat.min_eq_left high] using (congrArg List.length same).symm
    rw [len]
    cases hn : n with
    | none => exact win.small hn
    | some k =>
      rw [win.size k hn]
      exact bound k hn
  exact ⟨xs,shown,bytes,size,Output.bytesOfView shown bytes size⟩

theorem readyEvent {out : Output} (m : Models p f st s.live.store) (ok : readyOutput f st out = true) :
    ∃ event, out.event s.live.store = some event ∧ emit s out = .ok {data := s} := by
  cases out with
  | literal bs => exact ⟨_,rfl,rfl⟩
  | bytes q =>
    simp only [readyOutput,Bool.and_eq_true] at ok
    obtain ⟨xs,_,_,_,event⟩ := byteEvent m ok.2
    exact ⟨.inl xs,event,by simp [emit,event]⟩
  | scalar ty l =>
    simp only [readyOutput,Bool.and_eq_true,Option.any_eq_true] at ok
    obtain ⟨_,⟨d,decl,_⟩,ready⟩ := ok
    obtain ⟨v,_,got,_⟩ := fromRoot m decl ready
    exact ⟨.inr (ty,v),by simp [Output.event,got],by simp [emit,Output.event,got]⟩

theorem statement (law : Lends r needs)
    (all : ∀ (i : Nat) g, p.fns[i]? = some g → g.body.isSome = true → function r p g = true)
    {L : Nat → Nat} (below : Stacked r p M c.saved s.saved s.live.fid s.live.back s.live.dst L)
    (both : Synced b c s) (here : Stands p f s.live) (good : function r p f = true)
    (m : Models p f st s.live.store) (long : Sized p f L s.live.store) {w next : Window} {x : Stmt}
    (top : c.live.stack = .block w::k) (found : machine.fetch w = some (x,next)) (room : c.ticks < b.steps)
    {o : Out} (ok : stmt r p f x st = some o) (fine : Fine p f o (dest r p f (.block next::k)))
    (side : ∀ dst i args ghosts g, x.kind = .Call dst (.Fn i) args ghosts → p.fns[i]? = some g →
      needs p f g s.live.store args) :
    Held s (perform p s x.kind) (Ends r p M b c) := by
  obtain ⟨kind,site,span⟩ := x
  simp only [stmt,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded] at ok
  obtain ⟨_,quiet,ok⟩ := ok
  dsimp only at quiet ⊢
  have whole := ok
  have atom : ∀ u, atomic r p f st kind = some u → o = ⟨some u,[]⟩ →
      (∀ dst i args ghosts, kind ≠ .Call dst (.Fn i) args ghosts) → (∀ arg, kind ≠ .Return arg) →
      (∀ adv, adv = {} → plan p adv ⟨kind,site,span⟩ = .next) → Held s (perform p s kind) (Ends r p M b c) := by
    intro u made eq call ret plain
    subst eq
    refine performed' here quiet call ret (inner m made call) fun d ran ⟨adv,empty,m⟩ => ?_
    refine continues below here good (k' := .block next::k) (n := c.ticks+1) (w := false) ?_ empty m
      (long.fixed (insideFixed whole ran)) (fine.1 u rfl)
    rw [fetched' top found room (by rw [adv]),plain _ adv]
    exact ⟨rfl,rfl⟩
  cases kind
  case Let | Assign | Drop | BoundsCheck | RangeCheck | VariantCheck | Ghost =>
    simp only [action,Option.map_eq_some_iff] at ok
    obtain ⟨u,ok,rfl⟩ := ok
    exact atom u ok rfl (by simp) (by simp) (by rintro _ rfl; rfl)
  case Spawn | WithLock => simp [action,atomic,Static.atomic] at ok
  case Call dst callee args ghosts =>
    cases callee with
    | Fn i =>
      simp only [action,Option.map_eq_some_iff] at ok
      obtain ⟨u,ok,rfl⟩ := ok
      simp only [atomic] at ok
      cases is : printSite p dst i args ghosts with
      | none =>
        rw [is] at ok
        dsimp only at ok
        split at ok
        · rename_i read
          split at ok <;> try contradiction
          obtain ⟨g,fn,target⟩ := (Option.any_eq_true ..).mp read
          obtain ⟨l,rfl,rfl,rfl,native,decl⟩ := readParts target
          obtain ⟨t,received,_,m',fixed⟩ := readChecked here m quiet ok
          have go : reach p s (some l) i [] [] =
              .ok {data := {s with live := {s.live with store := t},input := nextInput s.input}} := by
            simp only [reach,fn,must,Bind.bind,Except.bind,native,output,Bool.or_true,Option.isSome_some,if_true,target,received]
          rw [performCall here quiet,go]
          refine continues (s := {s with input := nextInput s.input}) (d := {data := t}) below here good (k' := .block next::k)
            (n := c.ticks+1) (w := false) ?_ rfl m' (long.fixed fixed) (fine.1 u rfl)
          rw [fetched' top found room rfl]
          simp only [plan,invoke,fn,(byteDeclParts decl).1]
          exact ⟨rfl,rfl⟩
        exact enters law all below both here good m long top found room quiet ok (fine.1 u rfl) fun g fn => side _ _ _ _ g rfl fn
      | some out =>
        rw [is] at ok
        dsimp only at ok
        split at ok <;> try contradiction
        rename_i ready
        cases ok
        obtain ⟨_,_,sent⟩ := readyEvent (s := s) m ready
        simp only [printSite,Option.bind_eq_some_iff] at is
        obtain ⟨g,fn,printed⟩ := is
        obtain ⟨body,native⟩ := outputBody printed
        have go : reach p s dst i args ghosts = .ok (lifted s {data := s.live.store}) := by
          simp only [reach,fn,must,Bind.bind,Except.bind,native,printed,sent]; rfl
        rw [performCall here quiet,go]
        refine continues (d := {data := s.live.store}) below here good (k' := .block next::k)
          (n := c.ticks+1) (w := false) ?_ rfl m long (fine.1 st rfl)
        rw [fetched' top found room rfl]
        simp only [plan,invoke,fn,body]
        exact ⟨rfl,rfl⟩
  case Return arg => exact returns below both here good m long top found room quiet ok
  all_goals try simp only [action,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,
    Option.some.injEq,Prod.exists] at ok
  case If cond yes no =>
    obtain ⟨t,u,read,_,rfl,a,one,b',two,rfl⟩ := ok
    obtain ⟨q,t,eq,m⟩ := branchOk m read
    refine performed' (Q := (· = {data := t, advice := {condition := q}})) here quiet (by simp) (by simp)
      (by show Safe (Full.branch _ cond) _; rw [eq]; rfl) ?_
    rintro _ ran rfl
    refine continues below here good (k' := .block (machine.start (if q then yes else no))::.block next::k)
      (n := c.ticks+1) (w := false) ?_ rfl m (long.fixed (insideFixed whole ran)) (.self ?_)
    · rw [fetched' top found room rfl]; exact ⟨rfl,rfl⟩
    · have side : ∀ {code : Block} {z : Out}, block r p f code u = some z →
          (∀ e, z.next = some e → e ∈ a.next.toList ++ b'.next.toList) → (∀ x ∈ z.exits, x ∈ a.exits ++ b'.exits) →
          Flows r p f (machine.rest (machine.start code)) u (dest r p f (.block next::k)) := by
        intro code z ok here there
        rw [machine.init]
        refine ⟨z,ok,fun e eq => ?_,fun x inside => fine.2 x (there x inside)⟩
        obtain ⟨y,eq,sub⟩ := met (p := p) (f := f) (here e eq)
        exact (fine.1 y eq).after sub
      cases q
      · exact side two (fun e eq => by simp [eq]) (fun x inside => by simp [inside])
      · exact side one (fun e eq => by simp [eq]) (fun x inside => by simp [inside])
  case Switch scrutinee as =>
    obtain ⟨t,u,read,_,total,every,ok,rfl⟩ := ok
    have each : ∀ {as : List SwitchArm} {moved : Bool} {every : List Out}, arms r p f as moved t u = some every →
        ∀ (i : Nat) (y : SwitchArm), as[i]? = some y → ∃ w z, arrive p f moved t u y.pattern = some w ∧
          block r p f y.body w = some z ∧ z ∈ every := by
      intro as moved
      induction as with
      | nil => simp
      | cons y as ih =>
        intro every ok i y' at'
        simp only [arms,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
        obtain ⟨z,one,zs,rest,rfl⟩ := ok
        cases i with
        | zero =>
          simp at at'; subst at'
          obtain ⟨pat,code⟩ := y
          simp only [arm,Option.bind_eq_bind,Option.bind_eq_some_iff] at one
          obtain ⟨w,start,body⟩ := one
          exact ⟨w,z,start,body,by simp⟩
        | succ i =>
          obtain ⟨w,z',start,body,inside⟩ := ih rest i y' (by simpa using at')
          exact ⟨w,z',start,body,by simp [inside]⟩
    obtain ⟨i,pat,w',t',eq,at',start,m⟩ := selectOk m read total fun i pat at' => by
      simp only [List.getElem?_map,Option.map_eq_some_iff] at at'
      obtain ⟨y,at',rfl⟩ := at'
      obtain ⟨w,_,start,_⟩ := each ok i y at'
      exact ⟨w,start⟩
    simp only [List.getElem?_map,Option.map_eq_some_iff] at at'
    obtain ⟨y,at',rfl⟩ := at'
    obtain ⟨w2,z,start',body,inside⟩ := each ok i y at'
    rw [start] at start'; cases start'
    refine performed' (Q := (· = {data := t', advice := {arm := i}})) here quiet (by simp) (by simp)
      (by show Safe (select _ scrutinee _) _; rw [eq]; rfl) ?_
    rintro _ ran rfl
    refine continues below here good (k' := .block (machine.start y.body)::.block next::k)
      (n := c.ticks+1) (w := false) ?_ rfl m (long.fixed (insideFixed whole ran)) (.self ?_)
    · rw [fetched' top found room rfl]
      simp only [plan,at',act,moving,Config.set]
      exact ⟨rfl,rfl⟩
    · show Flows r p f (machine.rest (machine.start y.body)) w' (dest r p f (.block next::k))
      rw [machine.init]
      refine ⟨z,body,fun e eq => ?_,fun x here => fine.2 x (List.mem_flatMap.mpr ⟨z,inside,here⟩)⟩
      obtain ⟨y',eq',sub⟩ := met (p := p) (f := f) (List.mem_filterMap.mpr ⟨z,inside,eq⟩)
      exact (fine.1 y' eq').after sub
  case While head cond invs decs body unroll =>
    obtain ⟨z,ok,rfl⟩ := ok
    obtain ⟨i,sub,pass,back⟩ := settled (p := p) (f := f) ok
    refine performed' (Q := (· = {data := s.live.store})) here quiet (by simp) (by simp) rfl ?_
    rintro _ ran rfl
    refine continues below here good (k' := .loop ⟨site,head,cond,invs,decs,body⟩ .top true::.block next::k)
      (n := c.ticks+1) (w := false) ?_ rfl m (long.fixed (insideFixed whole ran)) ?_
    · rw [fetched' top found room rfl]; exact ⟨rfl,rfl⟩
    · refine .self ⟨i,sub,z,pass,back,fun e inside => ?_,fine.2⟩
      obtain ⟨y,eq,sub⟩ := met (p := p) (f := f) inside
      exact (fine.1 y eq).after sub
  case Break depth =>
    subst ok
    obtain ⟨st',sub,out⟩ := fine.2 (true,depth,st) (by simp)
    obtain ⟨k',eq,go⟩ := unwound (k := .block next::k) out
    refine performed' (Q := (· = {data := s.live.store})) here quiet (by simp) (by simp) rfl ?_
    rintro _ ran rfl
    refine continues below here good (k' := k') (n := c.ticks+1) (w := false) ?_ rfl m (long.fixed (insideFixed whole ran)) (go.after sub)
    rw [fetched' top found room rfl]
    simp only [plan,act,eq,moving,Config.set]
    trivial
  case Continue depth =>
    subst ok
    obtain ⟨st',sub,out⟩ := fine.2 (false,depth,st) (by simp)
    obtain ⟨k',eq,go⟩ := unwound (k := .block next::k) out
    refine performed' (Q := (· = {data := s.live.store})) here quiet (by simp) (by simp) rfl ?_
    rintro _ ran rfl
    refine continues below here good (k' := k') (n := c.ticks+1) (w := false) ?_ rfl m (long.fixed (insideFixed whole ran)) (go.after sub)
    rw [fetched' top found room rfl]
    simp only [plan,act,eq,moving,Config.set]
    trivial
  case Unreachable =>
    exact performed' (Q := fun _ => False) here quiet (by simp) (by simp) ⟨by simp,by simp,by simp⟩ fun _ _ => False.elim

#print axioms looped
#print axioms returns
#print axioms enters
#print axioms byteEvent
#print axioms readyEvent
#print axioms statement
end Makoto.S1.Raw.Full.Calls
