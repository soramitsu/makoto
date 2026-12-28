import DataCallConserve
import DataFullFaults

/-! Execution with calls, from package bytes and arguments. The data stack and
    the control stack move together, so the depth limit of the interpreter is
    the depth limit of the control machine. A run of the machine without calls
    is a run of this one. A caller outside lends a value in the slot of the
    parameter, as production does. An exclusive one stays there at the end. -/
namespace Makoto.S1.Raw.Full.Calls
open Schema
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

abbrev Result := Outcome Window State Value Fault
abbrev Good := Answer Window State Value

/-- The exclusive loans from outside. No place of a caller waits for them. -/
def loansOf (f : Func) : Targets := (mutsOf f).map fun k => (k,some ⟨k,[]⟩)

/-- The state in which a function starts from outside. -/
def boot (f : Func) (fid : Nat) (s : Store) (b : Budget) (input : Oracle := noInput) : State :=
  ⟨⟨fid,s,viewsOf f,loansOf f,none⟩,input,[],b.depth-1⟩

/-- The first store. A loan from outside comes as the value that it lends. -/
def prepare (p : Program) (f : Func) (args : List Value) : Option Store :=
  init p {f with params := f.params.map fun q => if q.mode = .Ghost then q else {q with mode := .Value}} args

def enter (p : Program) (fid : Nat) (args : List Value) (b : Budget) (n : Nat)
    (input : Oracle := noInput) : Result :=
  if b.depth = 0 then .rejected .limit 0 0 else
  match p.fns[fid]?, beginAt machine p fid with
  | some f, some c =>
    match prepare p f args with
    | some s => drive machine engine p f b n c (boot f fid s b input)
    | none => .rejected .invalid 0 0
  | _,_ => .rejected .invalid 0 0

def entry (bytes : List UInt8) (fid : Nat) (args : List Value) (b : Budget) (n : Nat)
    (input : Oracle := noInput) : Result :=
  match decode bytes with
  | some p => enter p fid args b n input
  | none => .rejected .invalid 0 0

variable {p : Program} {f g : Func} {fid n k i ticks : Nat} {args : List Value} {b : Budget}
variable {c z : Config Window} {s t : State} {d : Change} {v : Value} {why : Fault} {m r : Store}
variable {bytes : List UInt8} {out : Good}

theorem paramsMem {l n : Nat} {m : ParamMode} {qs : List Param} :
    l ∈ params m n qs ↔ ∃ i q, qs[i]? = some q ∧ q.mode = m ∧ l = n+i := by
  induction qs generalizing n with
  | nil => simp [params]
  | cons q qs ih =>
    have tail : (∃ i q', (q::qs)[i]? = some q' ∧ q'.mode = m ∧ l = n+i) ↔
        (q.mode = m ∧ l = n) ∨ ∃ i q', qs[i]? = some q' ∧ q'.mode = m ∧ l = n+1+i := by
      constructor
      · rintro ⟨i,q',at',mode,rfl⟩
        cases i with
        | zero => simp at at'; subst at'; exact .inl ⟨mode,rfl⟩
        | succ i => exact .inr ⟨i,q',by simpa using at',mode,by omega⟩
      · rintro (⟨mode,rfl⟩ | ⟨i,q',at',mode,rfl⟩)
        · exact ⟨0,q,rfl,mode,rfl⟩
        · exact ⟨i+1,q',by simpa using at',mode,by omega⟩
    rw [tail,params]
    split
    · rename_i mode; simp [ih,mode]
    · rename_i mode; simp [ih,mode]

theorem noParams {n : Nat} {m : ParamMode} {qs : List Param} (modes : ∀ q ∈ qs, q.mode = .Value) (other : m ≠ .Value) :
    params m n qs = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun l inside => ?_
  obtain ⟨i,q,at',mode,_⟩ := paramsMem.mp inside
  exact other (mode.symm.trans (modes q (List.mem_of_getElem? at')))

/-! What no statement changes: the bottom activation up to its store, the
    values that its shared parameters look at, and the number of activations
    together with the remaining room. -/

abbrev Tag := Nat × List Nat × Targets × Option Nat × List (Option Value)
def tag (a : Act) : Tag := (a.fid,a.views,a.back,a.dst,a.views.map (a.store.locals[·]?))
def State.tags (s : State) := s.acts.map tag
def State.bottom (s : State) := s.tags.getLast?
def State.depth (s : State) := s.room + s.saved.length

theorem tagSame {x : Act} {t : Store} (same : ∀ i ∈ x.views, t.locals[i]? = x.store.locals[i]?) :
    tag {x with store := t} = tag x := by
  simp only [tag,Prod.mk.injEq,true_and]
  exact List.map_congr_left same

theorem callStack {dst : Option Nat} {args : List Arg} {ghosts : List Spec}
    (clear : ∀ l ∈ s.live.views, l ∉ args.flatMap claimed) (ok : call p s dst i args ghosts = .ok d) : d.result = none ∧ d.advice = {} ∧ 0 < s.room ∧
      (∃ g, p.fns[i]? = some g ∧ signature g = true) ∧ d.data.room = s.room - 1 ∧
      ∃ x, d.data.tags = x :: s.tags := by
  simp only [call,bindOk,mustOk,reqOk,pureOk,Prod.exists,decide_eq_true_eq,Bool.and_eq_true] at ok
  obtain ⟨g,found,_,sig,vs,looks,back,t,given,_,_,_,room,rfl⟩ := ok
  refine ⟨rfl,rfl,room,⟨g,found,sig.1⟩,rfl,
    tag ⟨i,⟨vs ++ List.replicate (g.locals.length - vs.length) empty,[],[]⟩,looks.map (·.1),back,dst⟩,?_⟩
  simp only [State.tags,State.acts,List.map_cons]
  rw [tagSame (x := s.live) fun i view => ((lent given).1 i (clear i view)).2]

theorem answerStack (ok : answer p s m v = .ok d) : d.advice = {} ∧
    ((s.saved = [] ∧ d.result = some v ∧ d.data = {s with live := {s.live with store := m}}) ∨
     (s.saved ≠ [] ∧ d.result = none ∧ d.data.room = s.room + 1 ∧ ∃ x, s.tags = x :: d.data.tags)) := by
  unfold answer at ok
  split at ok
  · rename_i empty
    cases ok
    exact ⟨rfl,.inl ⟨empty,rfl,rfl⟩⟩
  · rename_i up rest saved
    simp only [bindOk,mustOk,reqOk,pureOk,Prod.exists] at ok
    obtain ⟨_,_,_,r,_,_,_,w,done,rfl⟩ := ok
    refine ⟨rfl,.inr ⟨by simp [saved],rfl,rfl,tag s.live,?_⟩⟩
    simp only [State.tags,State.acts,saved,List.map_cons]
    rw [tagSame (x := up) (t := {w with retired := r.retired ++ w.retired}) fun i view => ((resumed done).1 i view).2]

/-- An operation leaves the stack as it is. -/
theorem serveStack {op : HeapOp} {dst : Option Nat} {args : List Arg} {ghosts : List Spec}
    (clear : ∀ l ∈ s.live.views, l ∉ args.flatMap claimed) (ok : serve p s op g dst i args ghosts = .ok d) :
    d.result = none ∧ d.advice = {} ∧ d.data.tags = s.tags ∧ d.data.room = s.room := by
  simp only [serve,bindOk,mustOk,reqOk,pureOk,Prod.exists] at ok
  obtain ⟨_,_,vs,looks,back,t,given,_,_,ws,dead,v,_,_,_,e,done,rfl⟩ := ok
  obtain ⟨adv,⟨none,_⟩ | ⟨_,none,_,x,eq⟩⟩ := answerStack done
  · cases none
  · refine ⟨none,adv,?_,rfl⟩
    simp only [State.tags,State.acts,List.map_cons] at eq ⊢
    have eq := (List.cons.inj eq).2
    rw [tagSame (x := s.live) fun i view => ((lent given).1 i (clear i view)).2] at eq
    exact eq.symm

/-- A statement enters a callee, leaves the current one, or stays. A call that
    stays is one of an operation. -/
theorem stackMoves {k : StmtKind} (ok : perform p s k = .ok d) :
    (∃ dst i args ghosts g, k = .Call dst (.Fn i) args ghosts ∧ p.fns[i]? = some g ∧ signature g = true ∧
      d.result = none ∧ d.advice = {} ∧ 0 < s.room ∧ d.data.room = s.room - 1 ∧ ∃ x, d.data.tags = x :: s.tags) ∨
    (∃ dst i args ghosts g, k = .Call dst (.Fn i) args ghosts ∧ p.fns[i]? = some g ∧ g.body = none ∧
      d.advice = {} ∧ d.data.tags = s.tags ∧ d.data.room = s.room) ∨
    (∃ arg, k = .Return arg ∧ d.advice = {} ∧
      ((s.saved = [] ∧ (∃ v, d.result = some v) ∧ d.data.tags = s.tags ∧ d.data.room = s.room) ∨
       (s.saved ≠ [] ∧ d.result = none ∧ d.data.room = s.room + 1 ∧ ∃ x, s.tags = x :: d.data.tags))) ∨
    ((∀ dst i args ghosts, k ≠ .Call dst (.Fn i) args ghosts) ∧ (∀ arg, k ≠ .Return arg) ∧
      d.data.tags = s.tags ∧ d.data.room = s.room) := by
  simp only [perform,bindOk,mustOk,reqOk] at ok
  obtain ⟨g,here,_,quiet,ok⟩ := ok
  have clear := outsideViews quiet
  clear quiet here
  split at ok
  · rename_i dst i args ghosts
    simp only [reach,bindOk,mustOk] at ok
    obtain ⟨g',found,ok⟩ := ok
    split at ok
    · rename_i op is
      obtain ⟨none,adv,same,room⟩ := serveStack (fun l view hit => clear l view (by simp [touched,hit])) ok
      exact .inr (.inl ⟨dst,i,args,ghosts,g',rfl,found,opBody is,adv,same,room⟩)
    · split at ok
      · rename_i out is
        unfold emit at ok
        split at ok <;> try contradiction
        cases ok
        exact .inr (.inl ⟨dst,i,args,ghosts,g',rfl,found,(outputBody is).1,rfl,rfl,rfl⟩)
      · split at ok
        · rename_i read
          obtain ⟨_,_,_,_,_,decl⟩ := readParts read
          simp only [receive,bindOk,mustOk,pureOk] at ok
          obtain ⟨t,put,rfl⟩ := ok
          obtain ⟨same,_⟩ := resulted put
          refine .inr (.inl ⟨dst,i,args,ghosts,g',rfl,found,(byteDeclParts decl).1,rfl,?_,rfl⟩)
          simp only [State.tags,State.acts,List.map_cons]
          rw [tagSame (fun j h => (same j h).2)]
        obtain ⟨none,adv,room,⟨g,found,sig⟩,less,deep⟩ := callStack (fun l view hit => clear l view (by simp [touched,hit])) ok
        exact .inl ⟨dst,i,args,ghosts,g,rfl,found,sig,none,adv,room,less,deep⟩
  · rename_i arg
    have go : ∀ {m v}, (∀ i ∈ s.live.views, m.locals[i]? = s.live.store.locals[i]?) → answer p s m v = .ok d → d.advice = {} ∧
      ((s.saved = [] ∧ (∃ v, d.result = some v) ∧ d.data.tags = s.tags ∧ d.data.room = s.room) ∨
       (s.saved ≠ [] ∧ d.result = none ∧ d.data.room = s.room + 1 ∧ ∃ x, s.tags = x :: d.data.tags)) := by
      intro m v same ok
      obtain ⟨adv,⟨alone,out,data⟩ | deep⟩ := answerStack ok
      · exact ⟨adv,.inl ⟨alone,⟨v,out⟩,by
          rw [data]
          simp only [State.tags,State.acts,List.map_cons]
          rw [tagSame same],by rw [data]⟩⟩
      · exact ⟨adv,.inr deep⟩
    refine .inr (.inr (.inl ⟨arg,rfl,?_⟩))
    cases arg with
    | none => exact go (fun _ _ => rfl) ok
    | some o =>
      simp only [bindOk,mustOk,Prod.exists] at ok
      obtain ⟨_,_,read,ok⟩ := ok
      exact go (fun i view => (operandSame (clear i view) read).2) ok
  · rename_i call ret
    simp only [bindOk,pureOk] at ok
    obtain ⟨_,done,rfl⟩ := ok
    refine .inr (.inr (.inr ⟨fun _ _ _ _ eq => call _ _ _ _ eq,fun _ eq => ret _ eq,?_,rfl⟩))
    simp only [State.tags,State.acts,List.map_cons]
    rw [tagSame fun i view => (insideSame (clear i view) done).2]

theorem tagsLength (s : State) : s.tags.length = s.saved.length + 1 := by simp [State.tags,State.acts]

theorem keepsBottom {k : StmtKind} (ok : perform p s k = .ok d) :
    d.data.bottom = s.bottom ∧ d.data.depth = s.depth := by
  have size := tagsLength s
  have size' := tagsLength d.data
  have full : s.tags ≠ [] := fun h => by simp [h] at size
  have full' : d.data.tags ≠ [] := fun h => by simp [h] at size'
  have last : ∀ {x} {xs : List Tag}, xs ≠ [] → (x::xs).getLast? = xs.getLast? := by
    intro x xs ne; cases xs with
    | nil => contradiction
    | cons y ys => simp [List.getLast?_cons_cons]
  rcases stackMoves ok with ⟨_,_,_,_,_,_,_,_,_,_,room,less,x,eq⟩ | ⟨_,_,_,_,_,_,_,_,_,eq,same⟩ |
    ⟨_,_,_,⟨_,_,eq,same⟩ | ⟨_,_,more,x,eq⟩⟩ | ⟨_,_,eq,same⟩
  · refine ⟨by rw [State.bottom,eq,last full]; rfl,?_⟩
    rw [eq] at size'; simp only [List.length_cons] at size'
    simp only [State.depth]; omega
  · refine ⟨by rw [State.bottom,eq]; rfl,?_⟩
    rw [eq] at size'
    simp only [State.depth]; omega
  · refine ⟨by rw [State.bottom,eq]; rfl,?_⟩
    rw [eq] at size'
    simp only [State.depth]; omega
  · refine ⟨by rw [State.bottom,State.bottom,eq,last full'],?_⟩
    rw [eq] at size; simp only [List.length_cons] at size
    simp only [State.depth]; omega
  · refine ⟨by rw [State.bottom,eq]; rfl,?_⟩
    rw [eq] at size'
    simp only [State.depth]; omega

theorem effectKeeps (ok : effectAt machine engine p f s c.live.stack = .ok d) :
    d.data.bottom = s.bottom ∧ d.data.depth = s.depth := by
  unfold effectAt at ok
  split at ok <;> try contradiction
  · split at ok
    · exact keepsBottom ok
    · cases ok; exact ⟨rfl,rfl⟩
  · simp only [engine,branch,bindOk,reqOk,pureOk] at ok
    obtain ⟨_,quiet,e,done,rfl⟩ := ok
    refine ⟨?_,rfl⟩
    simp only [State.bottom,State.tags,State.acts,List.map_cons]
    rw [tagSame fun i view => (branchSame (fun hit => by
      have := List.all_eq_true.mp quiet i hit
      simp_all) done).2]
  · cases ok; exact ⟨rfl,rfl⟩

theorem runKeeps (ok : drive machine engine p f b n c s = .success out) :
    out.memory.bottom = s.bottom ∧ out.memory.depth = s.depth := by
  induction n generalizing c s out with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i d effectOk
    have here := effectKeeps effectOk
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    · cases rest : drive machine engine p f b n (step machine p b d.advice c).state d.data with
      | rejected => rw [rest] at ok; contradiction
      | success q =>
        rw [rest] at ok
        cases ok
        have later := ih rest
        exact ⟨later.1.trans here.1,later.2.trans here.2⟩
    · split at ok <;> try contradiction
      cases ok
      exact here

/-! The two stacks. -/

/-- Equal heights, no pending lock, and room for what the budget allows. -/
def Synced (b : Budget) (c : Config Window) (s : State) : Prop :=
  c.saved.length = s.saved.length ∧ s.depth + 1 = b.depth ∧
    c.live.unlock = false ∧ ∀ x ∈ c.saved, x.unlock = false

theorem planCall {adv : Advice} {dst : Option Nat} {i : Nat} {args : List Arg} {ghosts : List Spec} {code : Block}
    {site : Nat} {span : Span} (empty : adv = {}) (found : p.fns[i]? = some g) (body : g.body = some code) :
    plan p adv ⟨.Call dst (.Fn i) args ghosts,site,span⟩ = .call i false false code := by
  subst empty; simp [plan,invoke,found,body]

theorem hasBody (sig : signature g = true) : ∃ code, g.body = some code := by
  simp only [signature,Bool.and_eq_true,Option.isSome_iff_exists] at sig
  exact sig.1

/-- Statements other than `Return` and the call of a body keep the saved
    frames. -/
theorem quietStep {adv : Advice} {w next : Window} {k : Spine Window} {x : Stmt} (top : c.live.stack = .block w::k)
    (found : machine.fetch w = some (x,next)) (one : adv.moreTasks = false)
    (call : ∀ dst i args ghosts, x.kind = .Call dst (.Fn i) args ghosts → ∃ g, p.fns[i]? = some g ∧ g.body = none)
    (ret : ∀ arg, x.kind ≠ .Return arg)
    (lock : ∀ dst q i args, x.kind ≠ .WithLock dst q i args) :
    (step machine p b adv c).state.saved = c.saved ∧ (step machine p b adv c).state.live.unlock = c.live.unlock := by
  simp only [step,top,dispatch,found,fetch,one,Bool.and_false,Bool.false_eq_true,if_false]
  split
  · exact ⟨rfl,rfl⟩
  · obtain ⟨kind,site,span⟩ := x
    have atoms : ∀ {c' : Config Window}, (act machine b c' (atom adv)).state = c' := by
      intro c'; unfold atom; split <;> rfl
    cases kind <;> simp only [plan] <;> try (first | rw [atoms]; exact ⟨rfl,rfl⟩ | exact ⟨rfl,rfl⟩)
    case Call dst callee args ghosts =>
      cases callee
      obtain ⟨g,found,body⟩ := call _ _ _ _ rfl
      simp only [invoke,found,body]
      split
      · exact ⟨rfl,rfl⟩
      · split <;> exact ⟨rfl,rfl⟩
    case WithLock => exact absurd rfl (lock _ _ _ _)
    case Return => exact absurd rfl (ret _)
    case BoundsCheck | RangeCheck | VariantCheck => split <;> (try rw [atoms]) <;> exact ⟨rfl,rfl⟩
    case If => split <;> exact ⟨rfl,rfl⟩
    case Switch =>
      split
      · exact ⟨rfl,rfl⟩
      · split <;> exact ⟨rfl,rfl⟩
    case Break | Continue => simp only [act]; split <;> exact ⟨rfl,rfl⟩
    case Spawn =>
      split
      · exact ⟨rfl,rfl⟩
      · split <;> exact ⟨rfl,rfl⟩

theorem synced (both : Synced b c s) (go : Go machine engine p f b c s d) :
    Synced b (step machine p b d.advice c).state d.data := by
  obtain ⟨len,room,open',others⟩ := both
  obtain ⟨ok,_,running,none⟩ := go
  have depth := (effectKeeps ok).2
  match top : c.live.stack with
  | [] => rw [top] at ok; contradiction
  | .loop l q first::k =>
    rw [top] at ok
    have same : d.data.saved.length = s.saved.length := by
      cases q <;> simp only [effectAt] at ok
      case head =>
        simp only [engine,branch,bindOk,reqOk,pureOk] at ok
        obtain ⟨_,_,_,_,rfl⟩ := ok; rfl
      all_goals cases ok; rfl
    have frames : (step machine p b d.advice c).state.saved = c.saved ∧
        (step machine p b d.advice c).state.live.unlock = c.live.unlock := by
      simp only [step,top,dispatch]
      cases q <;> simp only [phaseStep]
      case body => exact ⟨rfl,rfl⟩
      all_goals split <;> (try split) <;> exact ⟨rfl,rfl⟩
    exact ⟨by rw [frames.1,same,len],by rw [depth,room],by rw [frames.2,open'],by rw [frames.1]; exact others⟩
  | .block w::k =>
    rw [top] at ok
    simp only [effectAt] at ok
    cases found : machine.fetch w with
    | none =>
      rw [found] at ok
      cases ok
      have frames : (step machine p b {} c).state.saved = c.saved ∧ (step machine p b {} c).state.live.unlock = c.live.unlock := by
        simp only [step,top,dispatch,found,fetch]; exact ⟨rfl,rfl⟩
      exact ⟨by rw [frames.1,len],room,by rw [frames.2,open'],by rw [frames.1]; exact others⟩
    | some pair =>
      obtain ⟨⟨kind,site,span⟩,next⟩ := pair
      rw [found] at ok
      have ok : perform p s kind = .ok d := ok
      have within : ¬ c.ticks + 1 > b.steps := by
        have := unspent (.inl running)
        simp only [spent,top,found,Option.isSome_some,Bool.true_and,decide_eq_false_iff_not] at this
        omega
      have size := tagsLength s
      have size' := tagsLength d.data
      rcases stackMoves ok with ⟨dst,i,args,ghosts,g,rfl,fn,sig,_,adv,_,_,x,eq⟩ |
        ⟨dst,i,args,ghosts,g,rfl,fn,body,adv,eq,_⟩ | ⟨arg,rfl,adv,deep⟩ | ⟨call,ret,eq,_⟩
      · obtain ⟨code,body⟩ := hasBody sig
        rw [eq] at size'
        simp only [List.length_cons] at size'
        have move : (step machine p b d.advice c).state.saved =
              {c.live with stack := .block next::k, waited := false} :: c.saved ∧
            (step machine p b d.advice c).state.live.unlock = false := by
          have go : (step machine p b d.advice c).status = .running := running
          revert go
          simp only [step,top,dispatch,found,fetch,adv,Bool.and_false,Bool.false_eq_true,if_false,within,
            planCall rfl fn body,act]
          split
          · simp
          · exact fun _ => ⟨rfl,rfl⟩
        refine ⟨by rw [move.1]; simp only [List.length_cons]; omega,by rw [depth,room],move.2,?_⟩
        rw [move.1]
        intro y here
        rcases List.mem_cons.mp here with rfl | here
        · exact open'
        · exact others y here
      · have frames := quietStep (p := p) (b := b) top found (adv := d.advice) (by rw [adv])
          (fun dst' i' args' ghosts' eq => by cases eq; exact ⟨g,fn,body⟩) (by simp) (by simp)
        have same : d.data.saved.length = s.saved.length := by rw [eq] at size'; omega
        exact ⟨by rw [frames.1,same,len],by rw [depth,room],by rw [frames.2,open'],by rw [frames.1]; exact others⟩
      · rcases deep with ⟨_,⟨v,some⟩,_⟩ | ⟨some,_,_,x,eq⟩
        · rw [none] at some; contradiction
        · rw [eq] at size
          simp only [List.length_cons] at size
          have plan' : plan p {} ⟨.Return arg,site,span⟩ = .ret := rfl
          cases saved : c.saved with
          | nil =>
            rw [saved] at len
            simp only [List.length_nil] at len
            exact absurd (List.eq_nil_of_length_eq_zero len.symm) some
          | cons y ys =>
            rw [saved] at len others
            simp only [List.length_cons] at len
            have move : (step machine p b d.advice c).state = ⟨y,ys,c.ticks+1⟩ := by
              simp only [step,top,dispatch,found,fetch,adv,Bool.and_false,Bool.false_eq_true,if_false,within,
                plan',act,saved]
            rw [move]
            exact ⟨by dsimp only; omega,by rw [depth,room],others y (by simp),fun z here => others z (by simp [here])⟩
      · have one : d.advice.moreTasks = false := by
          have := (performed ok).2
          cases kind <;> simp only [Listed] at this <;> (first
            | (obtain ⟨_,eq⟩ := this; rw [eq])
            | (obtain ⟨_,_,eq⟩ := this; rw [eq]))
        have lock : ∀ dst q i args, kind ≠ .WithLock dst q i args := by
          rintro dst q i args rfl
          simp only [perform,bindOk,inside,Full.perform] at ok
          obtain ⟨_,_,_,_,_,no,_⟩ := ok
          contradiction
        have frames := quietStep (p := p) (b := b) top found one
          (fun dst i args ghosts eq => absurd eq (call dst i args ghosts)) ret lock
        have same : d.data.saved.length = s.saved.length := by rw [eq] at size'; omega
        exact ⟨by rw [frames.1,same,len],by rw [depth,room],by rw [frames.2,open'],by rw [frames.1]; exact others⟩

theorem reachesSynced (both : Synced b c s) (path : Live machine engine p f b k c s z t) : Synced b z t := by
  induction path with
  | here => exact both
  | more go later ih => exact ih (synced both go)

/-! When a call has no room left. -/

theorem callLimit {dst : Option Nat} {args : List Arg} {ghosts : List Spec}
    (bad : call p s dst i args ghosts = .error .limit) :
    s.room = 0 ∧ ∃ g, p.fns[i]? = some g ∧ signature g = true := by
  simp only [call,bindError,mustError,reqError,mustOk,reqOk,pureError,reduceCtorEq,and_false,false_or,or_false,
    exists_const,Prod.exists,decide_eq_false_iff_not,and_true,Bool.and_eq_true] at bad
  obtain ⟨g,found,sig,_,_,_,_,_,_,full⟩ := bad
  exact ⟨by omega,g,found,sig.1⟩

theorem answerLimit : answer p s m v ≠ .error .limit := by
  unfold answer
  split
  · simp
  · simp only [ne_eq,bindError,mustError,reqError,pureError,reduceCtorEq,and_false,or_false,exists_false,
      not_false_eq_true]

/-- An operation takes no room. -/
theorem serveLimit {op : HeapOp} {dst : Option Nat} {args : List Arg} {ghosts : List Spec} :
    serve p s op g dst i args ghosts ≠ .error .limit := by
  intro bad
  simp only [serve,bindError,mustError,reqError,pureError,reduceCtorEq,and_false,or_false,false_or,exists_false,
    Prod.exists] at bad
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,bad⟩ := bad
  exact answerLimit bad

theorem insideElse {k : StmtKind} (other : ∀ q o, k ≠ .Assign q o) : inside f m k = Full.perform f m k := by
  cases k
  case Assign => exact absurd rfl (other _ _)
  all_goals rfl

theorem insideLimit {k : StmtKind} : inside f m k ≠ .error .limit := by
  intro bad
  cases k
  case Assign =>
    simp only [inside,write,bindError,mustError,reqError,pureError,reduceCtorEq,and_false,or_false,exists_false] at bad
  all_goals
    rw [insideElse (by simp),performBreaks (by simp)] at bad
    simp only [Breaks,reduceCtorEq,false_and] at bad
  case Let rv =>
    unfold Raises at bad
    split at bad <;> try exact bad
    · obtain ⟨_,_,_,_,_,no,_⟩ := bad; cases no
    · obtain ⟨_,_,_,_,_,_,_,bad⟩ := bad
      simp [Violates] at bad
    · obtain ⟨_,_,_,_,no,_⟩ := bad; cases no

/-- The data machine reports `limit` at a call exactly where the control
    machine would stop for its depth budget. -/
theorem deepest (both : Synced b c s) (room : spent machine b c = false)
    (bad : effectAt machine engine p f s c.live.stack = .error .limit) :
    (step machine p b {} c).status = .abort .depth ∧ s.saved.length + 1 = b.depth := by
  obtain ⟨len,height,_,_⟩ := both
  match top : c.live.stack with
  | [] => rw [top] at bad; simp [effectAt,engine] at bad
  | .loop l q first::k =>
    rw [top] at bad
    cases q <;> simp only [effectAt,reduceCtorEq] at bad
    simp only [engine,branch,bindError,reqError,pureError,reduceCtorEq,and_false,or_false,exists_false,false_or] at bad
    obtain ⟨_,_,bad⟩ := bad
    have := branchInvalid bad
    cases this
  | .block w::k =>
    rw [top] at bad
    simp only [effectAt] at bad
    cases found : machine.fetch w with
    | none => rw [found] at bad; cases bad
    | some pair =>
      obtain ⟨⟨kind,site,span⟩,next⟩ := pair
      rw [found] at bad
      replace bad : perform p s kind = .error .limit := bad
      have within : ¬ c.ticks + 1 > b.steps := by
        simp only [spent,top,found,Option.isSome_some,Bool.true_and,decide_eq_false_iff_not] at room
        omega
      simp only [perform,bindError,mustError,reqError,mustOk,reqOk,reduceCtorEq,and_false,false_or] at bad
      obtain ⟨g,_,_,quiet,bad⟩ := bad
      clear quiet
      split at bad
      · rename_i dst i args ghosts
        simp only [reach,bindError,mustError,mustOk,reduceCtorEq,and_false,false_or] at bad
        obtain ⟨g',_,bad⟩ := bad
        split at bad
        · exact absurd bad serveLimit
        split at bad
        · unfold emit at bad; split at bad <;> cases bad
        split at bad
        · simp only [receive,bindError,mustError,pureError,reduceCtorEq,and_false,exists_false,or_false] at bad
        obtain ⟨none,g,fn,sig⟩ := callLimit bad
        obtain ⟨code,body⟩ := hasBody sig
        have full : c.saved.length + 1 ≥ b.depth := by simp only [State.depth] at height; omega
        refine ⟨?_,by simp only [State.depth] at height; omega⟩
        simp only [step,top,dispatch,found,fetch,Bool.and_false,Bool.false_eq_true,if_false,within,
          planCall rfl fn body,act,full,if_true]
      · rename_i arg
        cases arg with
        | none => exact absurd bad answerLimit
        | some o =>
          simp only [bindError,mustError,reduceCtorEq,and_false,false_or] at bad
          obtain ⟨_,_,bad⟩ := bad
          exact absurd bad answerLimit
      · simp only [bindError,pureError,and_false,exists_false,or_false] at bad
        exact absurd bad insideLimit

/-! From the entry. -/

/-- An admitted start: a function that exists, a budget, and a store. -/
def Begins (p : Program) (fid : Nat) (args : List Value) (b : Budget) (f : Func) (c : Config Window) (s : Store) : Prop :=
  0 < b.depth ∧ p.fns[fid]? = some f ∧ beginAt machine p fid = some c ∧
    beginAt source p fid = some (erase machine c) ∧ prepare p f args = some s

/-- What a successful call guarantees. `r` is the last store. It has the final
    values of the exclusive parameters, the unchanged values of the shared
    ones, and nothing else that owns a box. The boxes of the other arguments
    are returned, retired or in an exclusive parameter, each once. -/
def Ensures (p : Program) (fid : Nat) (args : List Value) (b : Budget) (n : Nat) (out : Good) (input : Oracle := noInput) :=
  ∃ f c s r, Begins p fid args b f c s ∧ Correct machine engine p f b c (boot f fid s b input) out ∧
    out.memory = boot f fid r b out.memory.input ∧
    Raw.run source p b (erase machine c) out.choices = (.returned,erase machine out.state) ∧
    drive source engine p f b n (erase machine c) (boot f fid s b input) =
      .success ⟨erase machine out.state,out.memory,out.value,out.choices,out.history⟩ ∧
    out.value.live = true ∧ fits p false 64 f.ret out.value = true ∧
    (∀ k ∈ viewsOf f, r.locals[k]? = args[k]?) ∧ (∀ k ∈ mutsOf f, intact p f r k = true) ∧
    seen (viewsOf f ++ mutsOf f) 0 r.locals = [] ∧
    (out.value.owners ++ (r.retired ++ seen (viewsOf f) 0 r.locals)).Perm (seen (viewsOf f) 0 args) ∧
    (out.value.owners ++ (r.retired ++ seen (viewsOf f) 0 r.locals)).Nodup

theorem seenAll {xs : List Value} : seen [] n xs = xs.flatMap Value.owners := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    have := ih (n := n+1)
    simp only [seen,List.zipIdx_cons,List.flatMap_cons] at this ⊢
    rw [this]; simp

theorem prepared {s : Store} (ok : prepare p f args = some s) :
    s = ⟨args ++ List.replicate (f.locals.length - args.length) empty,[],[]⟩ ∧ args.length = f.params.length ∧
      args.length ≤ f.locals.length ∧ (∀ v ∈ args, v.live = true) ∧ (args.flatMap Value.owners).Nodup ∧ typed p f s = true := by
  obtain ⟨inputs,distinct,shape,_⟩ := initialized ok
  rw [inputs] at distinct
  simp only [prepare,init,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,Option.some.injEq,
    List.length_map] at ok
  obtain ⟨_,⟨count,few⟩,_,_,_,_,_,live,_,_,rfl⟩ := ok
  exact ⟨rfl,count,few,List.all_eq_true.mp live,distinct,shape⟩

theorem mutsBack : (loansOf f).map (·.1) = mutsOf f := by simp [loansOf,Function.comp_def]

variable {input : Oracle}

theorem bootBooks : engine.books (boot f fid m b input) = m.retired ++ seen (viewsOf f) 0 m.locals := by
  simp [Engine.books,engine,boot,State.acts,Act.ids]

theorem bootFirst (ok : prepare p f args = some m) :
    engine.books (boot f fid m b input) = seen (viewsOf f) 0 args ∧ (seen (viewsOf f) 0 args).Nodup := by
  obtain ⟨rfl,_,_,_,distinct,_⟩ := prepared ok
  exact ⟨by rw [bootBooks]; simp [seenPad],seenSub.nodup distinct⟩

theorem bootShape (index : p.fns[fid]? = some f) : engine.shape p g (boot f fid m b input) = typed p f m := by
  simp [engine,shape,boot,State.acts,index]

theorem bootSynced (depth : 0 < b.depth) (first : beginAt machine p fid = some c) : Synced b c (boot f fid m b input) := by
  simp only [beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at first
  obtain ⟨_,_,_,_,rfl⟩ := first
  exact ⟨rfl,by simp [State.depth,boot]; omega,rfl,by simp⟩

/-- A state with the bottom of the start and no caller is the start with
    another store, in which the shared parameters look at the same values. -/
theorem onlyBottom (same : s.bottom = (boot f fid m b input).bottom) (depth : s.depth = (boot f fid m b input).depth)
    (single : s.saved = []) : s = boot f fid s.live.store b s.input ∧
      ∀ i ∈ viewsOf f, s.live.store.locals[i]? = m.locals[i]? := by
  obtain ⟨⟨fid',store,views,back,dst⟩,_,saved,room⟩ := s
  subst single
  simp only [State.bottom,State.tags,State.acts,boot,List.map_cons,List.map_nil,tag,List.getLast?_singleton,
    Option.some.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl,rfl,same⟩ := same
  simp only [State.depth,boot,List.length_nil] at depth
  simp only [Nat.add_zero] at depth
  subst depth
  exact ⟨rfl,List.map_inj_left.mp same⟩

theorem opened (ok : enter p fid args b n input = .success out) :
    ∃ f c s, Begins p fid args b f c s ∧ drive machine engine p f b n c (boot f fid s b input) = .success out := by
  unfold enter at ok
  split at ok <;> try contradiction
  rename_i depth
  split at ok <;> try contradiction
  rename_i f c index start
  split at ok <;> try contradiction
  rename_i s ready
  refine ⟨f,c,s,⟨Nat.pos_of_ne_zero depth,index,start,?_,ready⟩,ok⟩
  rw [← initial machine,start]
  rfl

theorem starts {s : Store} (begins : Begins p fid args b f c s) :
    enter p fid args b n input = drive machine engine p f b n c (boot f fid s b input) := by
  obtain ⟨depth,index,start,_,ready⟩ := begins
  simp [enter,Nat.ne_of_gt depth,index,start,ready]

/-- A run that returns, with any number of nested calls. Every input box is
    retired, returned or given back exactly once. -/
theorem ensured (ok : enter p fid args b n input = .success out) : Ensures p fid args b n out input := by
  obtain ⟨f,c,s,begins,ran⟩ := opened ok
  obtain ⟨inputs,distinct⟩ := bootFirst (input := input) (fid := fid) (b := b) begins.2.2.2.2
  obtain ⟨first,count,_⟩ := prepared begins.2.2.2.2
  have all := correct lawful (by rw [inputs]; exact distinct) ran
  obtain ⟨shape,done,perm,unique',_⟩ := all.2.2.2.1
  obtain ⟨bottom,depth⟩ := runKeeps ran
  have parts := done
  simp only [engine,finish,Bool.and_eq_true,List.isEmpty_iff] at parts
  obtain ⟨⟨⟨single,clear⟩,live⟩,rest⟩ := parts
  obtain ⟨eq,views⟩ := onlyBottom bottom depth single
  have clear : seen (viewsOf f ++ mutsOf f) 0 out.memory.live.store.locals = [] := by
    rw [eq] at clear
    simpa only [boot,mutsBack] using clear
  have ends : fits p false 64 f.ret out.value = true ∧ ∀ k ∈ mutsOf f, intact p f out.memory.live.store k = true := by
    rw [eq] at rest
    simp only [boot,begins.2.1,Bool.and_eq_true,List.all_eq_true] at rest
    exact ⟨rest.1,fun k inside => rest.2 (k,some ⟨k,[]⟩) (List.mem_map.mpr ⟨k,inside,rfl⟩)⟩
  have books : engine.held out.value ++ engine.books out.memory =
      out.value.owners ++ (out.memory.live.store.retired ++ seen (viewsOf f) 0 out.memory.live.store.locals) := by
    rw [eq,bootBooks]
    simp [engine,boot]
  rw [books] at perm unique'
  rw [inputs] at perm
  refine ⟨f,c,s,_,begins,all,eq,?_,?_,live,ends.1,fun k inside => ?_,ends.2,clear,perm,unique'⟩
  · rw [← projects machine,all.2.1]
    rfl
  · rw [← simulates,ran]
    rfl
  · obtain ⟨i,_,at',_,rfl⟩ := paramsMem.mp inside
    have near := (List.getElem?_eq_some_iff.mp at').choose
    rw [views _ inside,first]
    exact List.getElem?_append_left (by omega)

/-- The same from package bytes. -/
theorem sound (ok : entry bytes fid args b n input = .success out) :
    ∃ p, (∀ q, Represents bytes q ↔ q = p) ∧ Ensures p fid args b n out input := by
  unfold entry at ok
  split at ok <;> try contradiction
  rename_i p read
  exact ⟨p,unique read,ensured ok⟩

/-- A function that takes only values returns or retires every box. -/
theorem Ensures.values (done : Ensures p fid args b n out input) (index : p.fns[fid]? = some f)
    (plain : ∀ q ∈ f.params, q.mode = .Value) : ∃ r : Store, out.memory.live.store = r ∧ r.ids = [] ∧
      (out.value.owners ++ r.retired).Perm (args.flatMap Value.owners) ∧ (out.value.owners ++ r.retired).Nodup := by
  obtain ⟨g,_,_,r,⟨_,found,_⟩,_,eq,_,_,_,_,_,_,clear,perm,unique'⟩ := done
  rw [index] at found; cases found
  rw [show viewsOf f = [] from noParams plain (by simp)] at clear perm unique'
  rw [show mutsOf f = [] from noParams plain (by simp)] at clear
  simp only [List.append_nil,seenAll] at clear perm unique'
  rw [clear,List.append_nil] at perm unique'
  exact ⟨r,by rw [eq]; rfl,clear,perm,unique'⟩

/-- Every cut of an admitted call conserves the argument identities over the
    whole stack, also when the run later faults or never completes. What a
    shared parameter looks at belongs to the caller outside. -/
theorem reached {s : Store} (begins : Begins p fid args b f c s)
    (path : Live machine engine p f b k c (boot f fid s b input) z t) :
    shape p t = true ∧ (engine.books t).Perm (seen (viewsOf f) 0 args) ∧ (engine.books t).Nodup ∧
      k + rank b z ≤ rank b c ∧ Synced b z t := by
  obtain ⟨inputs,distinct⟩ := bootFirst (input := input) (fid := fid) (b := b) begins.2.2.2.2
  obtain ⟨⟨shape',perm,unique',_⟩,bound,_⟩ := preserved lawful path
    (by rw [bootShape begins.2.1]; exact (prepared begins.2.2.2.2).2.2.2.2.2) (by rw [inputs]; exact distinct)
  rw [inputs] at perm
  exact ⟨shape',perm,unique',bound,reachesSynced (bootSynced begins.1 begins.2.2.1) path⟩

/-- A rejection names the stack, statement and tick where it happened. -/
theorem refused {s : Store} (begins : Begins p fid args b f c s)
    (bad : enter p fid args b n input = .rejected why i ticks) :
    ∃ k z t, k ≤ n ∧ Live machine engine p f b k c (boot f fid s b input) z t ∧
      Stops machine engine p f b (n-k) z t why i ticks ∧
      shape p t = true ∧ (engine.books t).Perm (seen (viewsOf f) 0 args) ∧ (engine.books t).Nodup ∧
      Synced b z t := by
  rw [starts begins] at bad
  obtain ⟨k,z,t,le,path,stops⟩ := locateFailure bad
  obtain ⟨shape',perm,unique',_,both⟩ := reached begins path
  exact ⟨k,z,t,le,path,stops,shape',perm,unique',both⟩

/-- The last statement of a run that returns. -/
theorem lastStep {s : State} (ok : drive machine engine p f b n c s = .success out) :
    ∃ k z t d, Live machine engine p f b k c s z t ∧ spent machine b z = false ∧
      effectAt machine engine p f t z.live.stack = .ok d ∧ (step machine p b d.advice z).status = .returned ∧
      d.data = out.memory := by
  induction n generalizing c s out with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i room
    split at ok <;> try contradiction
    rename_i d effectOk
    split at ok <;> try contradiction
    rename_i shaped
    split at ok <;> try contradiction
    · rename_i running none
      cases rest : drive machine engine p f b n (step machine p b d.advice c).state d.data with
      | rejected => rw [rest] at ok; contradiction
      | success q =>
        rw [rest] at ok
        cases ok
        obtain ⟨k,z,t,e,path,last⟩ := ih rest
        exact ⟨k+1,z,t,e,.more ⟨effectOk,shaped,running,none⟩ path,last⟩
    · rename_i returned _
      split at ok <;> try contradiction
      cases ok
      exact ⟨0,c,s,d,.here c s,by simpa using room,effectOk,returned,rfl⟩

/-! The machine without calls. -/

/-- One activation without loans. -/
def lone (fid : Nat) (s : Store) (b : Budget) : State := ⟨⟨fid,s,[],[],none⟩,noInput,[],b.depth-1⟩

theorem bootLone (plain : ∀ q ∈ f.params, q.mode = .Value) : boot f fid m b = lone fid m b := by
  simp only [boot,lone,loansOf,mutsOf,viewsOf,noParams plain (show ParamMode.Ref ≠ .Value by simp),
    noParams plain (show ParamMode.RefMut ≠ .Value by simp),List.map_nil]

theorem prepareSame (plain : ∀ q ∈ f.params, q.mode = .Value) : prepare p f args = init p f args := by
  have same : (f.params.map fun q => if q.mode = .Ghost then q else {q with mode := .Value}) = f.params := by
    refine (List.map_congr_left fun q inside => ?_).trans (List.map_id _)
    have := plain q inside
    cases q; simp_all
  exact congrArg (fun qs => init p {f with params := qs} args) same

theorem initPlain (ok : init p f args = some m) : ∀ q ∈ f.params, q.mode = .Value := by
  simp only [init,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded] at ok
  obtain ⟨_,_,_,order,_⟩ := ok
  intro q inside
  obtain ⟨i,low,rfl⟩ := List.mem_iff_getElem.mp inside
  have := List.all_eq_true.mp order (f.params[i],i) (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem low))
  simp only [Bool.and_eq_true,decide_eq_true_eq] at this
  exact this.2

theorem loneShape (index : p.fns[fid]? = some f) : engine.shape p g (lone fid m b) = typed p f m := by
  simp [engine,shape,lone,State.acts,index]

def wrap (fid : Nat) (b : Budget) (d : Full.Change) : Change := ⟨lone fid d.data b,d.advice,d.result⟩

theorem insideOk {k : StmtKind} {e : Full.Change} (ok : Full.perform f m k = .ok e) : inside f m k = .ok e := by
  cases k
  case Assign q o =>
    simp only [Full.perform,bindOk,mustOk,reqOk,pureOk,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨root,decl,_,⟨free,past⟩,x,read,u,stored,rfl⟩ := ok
    have none : f.params[q.localId]? = none := List.getElem?_eq_none past
    simp only [inside,write,bindOk,mustOk,reqOk,pureOk]
    exact ⟨(),by simp [writable,none,decl,free],x,read,u,stored,rfl⟩
  all_goals exact ok

theorem insideError {k : StmtKind} (real : why ≠ .invalid) (bad : Full.perform f m k = .error why) :
    inside f m k = .error why := by
  cases k
  case Assign => exact ((performBreaks real).mp bad).elim
  all_goals exact bad

theorem performWrap {k : StmtKind} {e : Full.Change} (index : p.fns[fid]? = some f) (ok : Full.perform f m k = .ok e) :
    perform p (lone fid m b) k = .ok (wrap fid b e) := by
  have quiet : ((touched k).all fun l => !(lone fid m b).live.views.contains l) = true := by simp [lone]
  simp only [perform,bindOk]
  refine ⟨f,mustOk.mpr index,(),reqOk.mpr quiet,?_⟩
  clear quiet
  split
  · cases ok
  · rename_i arg
    cases arg with
    | none => cases ok; rfl
    | some o =>
      simp only [Full.perform,bindOk,mustOk,pureOk] at ok
      obtain ⟨⟨v,t⟩,read,rfl⟩ := ok
      simp only [bindOk,mustOk]
      exact ⟨(v,t),read,rfl⟩
  · simp only [bindOk,pureOk]
    exact ⟨e,insideOk ok,rfl⟩

theorem performFault {k : StmtKind} (index : p.fns[fid]? = some f) (real : why ≠ .invalid)
    (bad : Full.perform f m k = .error why) : perform p (lone fid m b) k = .error why := by
  have quiet : ((touched k).all fun l => !(lone fid m b).live.views.contains l) = true := by simp [lone]
  simp only [perform]
  refine bindError.mpr (.inr ⟨f,mustOk.mpr index,bindError.mpr (.inr ⟨(),reqOk.mpr quiet,?_⟩)⟩)
  clear quiet
  split
  · exact ((performBreaks real).mp bad).elim
  · exact ((performBreaks real).mp bad).elim
  · exact bindError.mpr (.inl (insideError real bad))

theorem branchWrap {o : Operand} {e : Full.Change} (ok : Full.branch m o = .ok e) :
    branch (lone fid m b) o = .ok (wrap fid b e) := by
  simp only [branch,bindOk,pureOk]
  exact ⟨(),reqOk.mpr (by simp [lone]),e,ok,rfl⟩

theorem effectWrap {e : Full.Change} (index : p.fns[fid]? = some f)
    (ok : effectAt machine Full.engine p f m c.live.stack = .ok e) :
    effectAt machine engine p g (lone fid m b) c.live.stack = .ok (wrap fid b e) := by
  match top : c.live.stack with
  | [] => rw [top] at ok; cases ok
  | .loop l .head first::k => rw [top] at ok; exact branchWrap ok
  | .loop l .top first::k | .loop l .body first::k => rw [top] at ok; cases ok; rfl
  | .block w::k =>
    rw [top] at ok
    simp only [effectAt] at ok ⊢
    cases found : machine.fetch w with
    | none => rw [found] at ok; cases ok; rfl
    | some pair => rw [found] at ok; exact performWrap index ok

theorem effectFault (index : p.fns[fid]? = some f) (real : why ≠ .invalid)
    (bad : effectAt machine Full.engine p f m c.live.stack = .error why) :
    effectAt machine engine p g (lone fid m b) c.live.stack = .error why := by
  match top : c.live.stack with
  | [] => rw [top] at bad; cases bad; exact absurd rfl real
  | .loop l .head first::k => rw [top] at bad; exact absurd (branchInvalid bad) real
  | .loop l .top first::k | .loop l .body first::k => rw [top] at bad; cases bad
  | .block w::k =>
    rw [top] at bad
    simp only [effectAt] at bad ⊢
    cases found : machine.fetch w with
    | none => rw [found] at bad; cases bad
    | some pair => rw [found] at bad; exact performFault index real bad

/-- The memory of a run without calls, as a stack of one activation. -/
def raised (fid : Nat) (b : Budget) (out : Full.Good) : Good :=
  ⟨out.state,lone fid out.memory b,out.value,out.choices,out.history.map (lone fid · b)⟩

theorem finishWrap (index : p.fns[fid]? = some f) :
    engine.finish p g (lone fid m b) v = Full.engine.finish p f m v := by
  simp [engine,Full.engine,finish,Full.finish,lone,seenAll,Store.ids,index]

/-- Every run of the machine without calls, and every fault it names, is the
    same run or fault of this machine. -/
theorem agrees (index : p.fns[fid]? = some f) :
    (∀ out, drive machine Full.engine p f b n c m = .success out →
      drive machine engine p g b n c (lone fid m b) = .success (raised fid b out)) ∧
    (∀ why i ticks, why ≠ .invalid → drive machine Full.engine p f b n c m = .rejected why i ticks →
      drive machine engine p g b n c (lone fid m b) = .rejected why i ticks) := by
  induction n generalizing c m with
  | zero =>
    refine ⟨fun out ok => by contradiction,fun why i ticks real bad => ?_⟩
    cases bad; rfl
  | succ n ih =>
    have shapes : ∀ x, engine.shape p g (lone fid x b) = Full.engine.shape p f x := fun x => loneShape index
    rw [drive,drive]
    dsimp only
    cases over : spent machine b c with
    | true =>
      simp only [if_true]
      exact ⟨fun _ ok => (by cases ok),fun _ _ _ _ bad => by cases bad; rfl⟩
    | false =>
      simp only [Bool.false_eq_true,if_false]
      cases effect : effectAt machine Full.engine p f m c.live.stack with
      | error e =>
        refine ⟨fun _ ok => (by cases ok),fun why i ticks real bad => ?_⟩
        cases bad
        rw [effectFault index real effect]
      | ok e =>
        rw [effectWrap (g := g) (b := b) index effect]
        simp only [wrap,shapes]
        split
        · split
          · obtain ⟨good,faulty⟩ := ih (c := (step machine p b e.advice c).state) (m := e.data)
            constructor
            · intro out ok
              cases rest : drive machine Full.engine p f b n (step machine p b e.advice c).state e.data with
              | rejected => rw [rest] at ok; cases ok
              | success q =>
                rw [rest] at ok; cases ok
                rw [good q rest]; rfl
            · intro why i ticks real bad
              cases rest : drive machine Full.engine p f b n (step machine p b e.advice c).state e.data with
              | success q => rw [rest] at bad; cases bad
              | rejected =>
                rw [rest] at bad; cases bad
                rw [faulty _ _ _ real rest]; rfl
          · rename_i v status value
            rw [finishWrap index]
            split
            · exact ⟨fun _ ok => (by cases ok; rfl),fun _ _ _ _ bad => by cases bad⟩
            · exact ⟨fun _ ok => (by cases ok),fun _ _ _ _ bad => by cases bad; rfl⟩
          · exact ⟨fun _ ok => (by cases ok),fun _ _ _ _ bad => by cases bad; rfl⟩
        · exact ⟨fun _ ok => (by cases ok),fun _ _ _ _ bad => by cases bad; rfl⟩

theorem entryAgrees : (∀ out, Full.entry bytes fid args b n = .success out →
      entry bytes fid args b n = .success (raised fid b out)) ∧
    (∀ why i ticks, why ≠ .invalid → Full.entry bytes fid args b n = .rejected why i ticks →
      entry bytes fid args b n = .rejected why i ticks) := by
  have none : ∀ (x : Result) i ticks, (∀ out, (.rejected .invalid i ticks : Full.Result) = .success out →
        x = .success (raised fid b out)) ∧
      ∀ why j k, why ≠ .invalid → (.rejected .invalid i ticks : Full.Result) = .rejected why j k → x = .rejected why j k :=
    fun _ _ _ => ⟨fun _ ok => (by cases ok),fun _ _ _ real bad => by cases bad; exact absurd rfl real⟩
  simp only [Full.entry,entry]
  cases decode bytes with
  | none => exact none _ 0 0
  | some p =>
    simp only [Full.enter,enter]
    by_cases empty : b.depth = 0
    · simp only [empty,if_true]
      exact ⟨fun _ ok => (by cases ok),fun _ _ _ _ bad => by cases bad; rfl⟩
    · simp only [empty,if_false]
      cases index : p.fns[fid]? with
      | none => exact none _ 0 0
      | some f =>
        cases beginAt machine p fid with
        | none => exact none _ 0 0
        | some c =>
          dsimp only
          cases ready : init p f args with
          | none => exact none _ 0 0
          | some s =>
            have plain := initPlain ready
            simp only [prepareSame plain,ready,bootLone plain]
            exact agrees index

#print axioms stackMoves
#print axioms runKeeps
#print axioms synced
#print axioms deepest
#print axioms sound
#print axioms reached
#print axioms refused
#print axioms agrees
#print axioms entryAgrees
end Makoto.S1.Raw.Full.Calls
