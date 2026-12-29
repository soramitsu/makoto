import DataCallRun

/-! Restore hidden functions after a successful run. A hidden slot
    retains the original declaration, including its local layout, but
    has neither a body nor an intrinsic. Clearing both fields prevents
    the projection from turning a body into a builtin implementation.
    No assumption on calls in the retained code or on the oracle. -/
namespace Makoto.S1.Raw.Full.Calls.Extend
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Agrees (q p : Program) : Prop where
  types : q.types = p.types
  consts : q.consts = p.consts
  slot : ∀ i : Nat, q.fns[i]? = p.fns[i]? ∨
    ∃ g : Func, p.fns[i]? = some g ∧ q.fns[i]? = some {g with body := none, intrinsic := none}

variable {q p : Program} {i : Nat} {f : Func} {b : Budget} {n : Nat}
  {s : State} {c : Config Window} {d : Change} {x : StmtKind}

theorem project (atSlot : p.fns[i]? = some f) :
    Agrees {p with fns := (p.fns.map fun g => {g with body := none, intrinsic := none}).set i f} p := by
  refine ⟨rfl,rfl,fun j => ?_⟩
  by_cases same : j = i
  · subst j
    have lt : i < p.fns.length := (List.getElem?_eq_some_iff.mp atSlot).choose
    exact .inl (by rw [atSlot]; simp [lt])
  · simp only [List.getElem?_set_ne (Ne.symm same),List.getElem?_map]
    cases a : p.fns[j]? with
    | none => exact .inl rfl
    | some g => exact .inr ⟨g,rfl,rfl⟩

theorem fitEq (ext : Agrees q p) : fits q = fits p := by
  funext holes n
  induction n with
  | zero => funext ty v; rw [fits,fits]
  | succ n ih =>
    funext ty v
    unfold fits
    split <;> try rfl
    all_goals
      rename_i eq
      first | cases eq | rename_i h; cases h
      simp only [ext.types,ih]

theorem sliceEq (ext : Agrees q p) : slices q = slices p := by
  funext n
  induction n with
  | zero => funext ty; cases ty <;> rfl
  | succ n ih =>
    funext ty
    cases ty <;> try rfl
    simp only [slices,ext.types,ih]

theorem lendEq (ext : Agrees q p) : lend q = lend p := by
  have step : pass q = pass p := by
    funext slice store k mode arg
    cases mode <;> cases arg <;> try rfl
    simp only [pass,Constant.bytes,ext.consts]
  funext test store k params args
  induction params generalizing args k store with
  | nil => cases args <;> rfl
  | cons param params ih =>
    cases args with
    | nil => rfl
    | cons a args => simp only [lend,step,ih]

theorem prepareEq (ext : Agrees q p) : prepare q = prepare p := by
  funext g args
  have ht : typed q = typed p := by funext x y; simp only [typed,fitEq ext]
  simp only [prepare,init,ht]

theorem shapeEq (ext : Agrees q p) : shape q = shape p := by
  funext state
  unfold shape
  apply congrArg (List.all state.acts)
  funext a
  rcases ext.slot a.fid with same | ⟨g,atP,atQ⟩
  · rw [same]
    simp only [typed,fitEq ext]
  · simp only [atP,atQ,typed,fitEq ext]

theorem finishEq (ext : Agrees q p) : finish q = finish p := by
  funext state val
  rcases ext.slot state.live.fid with same | ⟨g,atP,atQ⟩
  · simp only [finish,same,intact,fitEq ext]
  · simp only [finish,atP,atQ,intact,fitEq ext]

theorem answerEq (ext : Agrees q p) : answer q = answer p := by
  funext state t val
  rcases ext.slot state.live.fid with same | ⟨g,atP,atQ⟩
  · simp only [answer,same,fitEq ext]
  · simp only [answer,atP,atQ,fitEq ext,must,bind,Except.bind]

theorem elemsEq (ext : Agrees q p) : elems q = elems p := by
  funext g k
  simp only [elems,sliceEq ext]

theorem serveEq (ext : Agrees q p) : serve q = serve p := by
  funext state op g dst fid args ghosts
  simp only [serve,lendEq ext,elemsEq ext,answerEq ext]

variable {dst : Option Nat} {args : List Arg} {ghosts : List Spec}

/-- Successful dispatch cannot refer to a hidden slot. -/
theorem dispatchEq (ext : Agrees q p)
    (ok : reach q s dst i args ghosts = .ok d) : q.fns[i]? = p.fns[i]? := by
  rcases ext.slot i with same | ⟨g,_,atQ⟩
  · exact same
  let hidden := {g with body := none, intrinsic := none}
  have op : opOf hidden = none := rfl
  have rd : readTarget hidden dst args ghosts = false := by
    simp [readTarget,byteDecl,hidden,opOf]
  have pr : output hidden dst args ghosts = none := by
    unfold output
    split
    · rfl
    · simp only [hidden,Option.bind_eq_bind]
      apply (show ∀ x : Option Unit, x.bind (fun _ => (none : Option Output)) = none from
        by intro x; cases x <;> rfl)
  have blocked : call q s dst i args ghosts = .error .invalid := by
    simp only [call,atQ,must,bind,Except.bind]
    rfl
  change q.fns[i]? = some hidden at atQ
  simp only [reach,atQ,must,bind,Except.bind,op,pr,rd,Bool.false_eq_true,ite_false,blocked] at ok
  contradiction

theorem reachEq (ext : Agrees q p) (ok : reach q s dst i args ghosts = .ok d) :
    reach p s dst i args ghosts = .ok d := by
  have atSlot := dispatchEq ext ok
  have activate : call q s dst i args ghosts = call p s dst i args ghosts := by
    simp only [call,atSlot,elemsEq ext,lendEq ext]
  simp only [reach,atSlot,serveEq ext,activate] at ok
  exact ok

theorem localEq (g : Func) (t : Store) (k : StmtKind) :
    inside {g with body := none, intrinsic := none} t k = inside g t k := by
  cases k <;> rfl

theorem performed (ext : Agrees q p) (ok : perform q s x = .ok d) :
    perform p s x = .ok d := by
  simp only [perform,bindOk,mustOk,reqOk] at ok ⊢
  obtain ⟨g,atQ,u,quiet,did⟩ := ok
  have lookup : ∃ h, p.fns[s.live.fid]? = some h ∧
      ∀ k, inside g s.live.store k = inside h s.live.store k := by
    rcases ext.slot s.live.fid with same | ⟨h,atP,masked⟩
    · exact ⟨g,same.symm.trans atQ,fun _ => rfl⟩
    · rw [masked] at atQ
      cases atQ
      exact ⟨h,atP,localEq _ _⟩
  obtain ⟨h,atP,same⟩ := lookup
  refine ⟨h,atP,u,quiet,?_⟩
  split at did
  · exact reachEq ext did
  · simp only [answerEq ext] at did
    exact did
  · simp only [same] at did
    exact did

theorem planned (ext : Agrees q p) (ok : perform q s x = .ok d)
    (a : Advice) (site : Nat) (span : Span) :
    plan q a ⟨x,site,span⟩ = plan p a ⟨x,site,span⟩ := by
  cases x <;> try rfl
  case Call dst callee args ghosts =>
    cases callee
    simp only [perform,bindOk,mustOk,reqOk] at ok
    obtain ⟨_,_,_,_,did⟩ := ok
    simp only [plan,invoke,dispatchEq ext did]
  case WithLock =>
    simp only [perform,bindOk,mustOk,reqOk] at ok
    obtain ⟨_,_,_,_,did⟩ := ok
    simp only [inside,Full.perform] at did
    obtain ⟨_,bad,_⟩ := did
    contradiction

theorem advanced (ext : Agrees q p)
    (ok : effectAt machine engine q f s c.live.stack = .ok d) :
    effectAt machine engine p f s c.live.stack = .ok d ∧
      step machine q b d.advice c = step machine p b d.advice c := by
  cases top : c.live.stack with
  | nil => rw [top] at ok; contradiction
  | cons head tail =>
    rw [top] at ok
    cases head with
    | loop l phase flag =>
      cases phase <;> exact ⟨ok,by rw [step,step,top]; rfl⟩
    | block w =>
      simp only [effectAt] at ok ⊢
      cases found : machine.fetch w with
      | none =>
        rw [found] at ok
        exact ⟨ok,by simp only [step,top,dispatch,found,fetch]⟩
      | some pair =>
        obtain ⟨⟨k,site,sp⟩,next⟩ := pair
        rw [found] at ok
        change perform q s k = .ok d at ok
        refine ⟨performed ext ok,?_⟩
        simp only [step,top,dispatch,found,fetch,planned ext ok]

theorem execute (ext : Agrees q p) {out : Good}
    (ok : drive machine engine q f b n c s = .success out) :
    drive machine engine p f b n c s = .success out := by
  induction n generalizing c s out with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ok ⊢
    split at ok <;> try contradiction
    rename_i free
    rw [if_neg free]
    cases eff : effectAt machine engine q f s c.live.stack with
    | error => rw [eff] at ok; contradiction
    | ok d =>
      obtain ⟨did,move⟩ := advanced (b := b) ext eff
      rw [eff] at ok
      rw [did]
      dsimp only at ok ⊢
      have shape : engine.shape q f = engine.shape p f := shapeEq ext
      have finish : engine.finish q f = engine.finish p f := finishEq ext
      rw [move,shape,finish] at ok
      split at ok <;> try contradiction
      rename_i typed
      rw [if_pos typed]
      cases st : (step machine p b d.advice c).status <;> cases value : d.result <;>
        rw [st,value] at ok <;> try exact ok
      cases ran : drive machine engine q f b n (step machine p b d.advice c).state d.data with
      | rejected => rw [ran] at ok; contradiction
      | success a =>
        rw [ran] at ok
        rw [ih ran]
        exact ok

/-- Transfer the complete answer including the final cursor, oracle,
    advice choices and ownership history at the original budget. -/
theorem enter (ext : Agrees q p) {vs : List Value} {stream : Oracle} {out : Good}
    (ok : Calls.enter q i vs b n stream = .success out) :
    Calls.enter p i vs b n stream = .success out := by
  obtain ⟨f,z,t,⟨depth,idx,start,_,ready⟩,ran⟩ := opened ok
  have same : q.fns[i]? = p.fns[i]? := by
    rcases ext.slot i with same | ⟨g,_,masked⟩
    · exact same
    · simp [beginAt,masked] at start
  have first : beginAt machine p i = some z := by
    simpa only [beginAt,same] using start
  rw [same] at idx
  rw [prepareEq ext] at ready
  simp only [Calls.enter,Nat.ne_of_gt depth,if_false,idx,first,ready]
  exact execute ext ran

#print axioms project
#print axioms execute
#print axioms enter
end Makoto.S1.Raw.Full.Calls.Extend
