import GateRawTypedShape

/-! The same instruction relation with the driver's shape test on the
    result of every single operation, including a suspended caller and
    each administrative transition. Only a final return needs a value. -/
namespace Makoto.S1.GateRaw.Typed
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

inductive Walk (p : Schema.Program) (f : Func) (obs : Obs) : Node → Node → Answer → Prop
  | idle (c : Node) (typed : Calls.shape p c.memory = true) : Walk p f obs c c none
  | ordinary {c d : Cursor} {s t : Calls.State} {a : Raw.Advice} {v : Answer}
      {w : World} {rs : Replies}
      (effect : effectAt Raw.source Calls.engine p f s c.live.stack =
        .ok {data := t,advice := a,result := v})
      (typed : Calls.shape p t = true) (control : Advances p a c d v) :
      Walk p f obs ⟨c,s,w,rs⟩ ⟨d,t,w,rs⟩ v
  | host {sp : Span} {code : Raw.Block} {tail : Stack} {n : Nat}
      {s t : Store} {w u : World} {r : Host.Reply} {rs : Replies} {d : Cursor}
      (effect : HostLive.step p f GateLive.kind obs s w r = some (t,u))
      (typed : Calls.shape p (frame t) = true)
      (controlStep : Advances p {} (control (.block (⟨GateLive.kind,2,sp⟩ :: code) :: tail) n) d none) :
      Walk p f obs (atMain (.block (⟨GateLive.kind,2,sp⟩ :: code) :: tail) n s w (r::rs))
        ⟨d,frame t,u,rs⟩ none
  | thenDo {c d e : Node} {v : Answer} (first : Walk p f obs c d none)
      (last : Walk p f obs d e v) : Walk p f obs c e v

variable {p : Schema.Program} {f g : Func} {sp gp : Spans} {c d : Node}
  {obs : Obs} {v : Answer} {s t : Store} {w : World} {rs : Replies} {n : Nat}
  {tail : Stack} {code : Raw.Block} {a : Host.State} {r : Host.Reply}

theorem Walk.path (walk : Walk p f obs c d v) : Path p f obs c d v := by
  induction walk with
  | idle => exact .idle _
  | ordinary effect _ act => exact .ordinary effect act
  | host effect _ act => exact .host effect act
  | thenDo _ _ first last => exact .thenDo first last

theorem Walk.final (walk : Walk p f obs c d v) : Calls.shape p d.memory = true := by
  induction walk with
  | idle _ typed | ordinary _ typed _ | host _ typed _ => exact typed
  | thenDo _ _ _ last => exact last

/-- A fetched original instruction always costs exactly one tick before
    control dispatch. Separate this fact from the local typing arguments. -/
theorem advance {k : StmtKind} {i : Nat} {span : Span} {c : Cursor}
    {adv : Raw.Advice} {out : Answer} {op : Raw.Op}
    (plan : Raw.plan p adv ⟨k,i,span⟩ = op) (plain : Raw.locking ⟨k,i,span⟩ = false)
    (finish : ∀ m, let e := Raw.act Raw.source ⟨m,2⟩ (control (.block code :: tail) (n+1)) op
                   (e.status,e.state) = (status out,c)) :
    Advances p adv (control (.block (⟨k,i,span⟩::code) :: tail) n) c out := by
  intro m room
  have enough : ¬ n+1 > m := by change n < m at room; omega
  simp only [Raw.step,control,Raw.dispatch,Raw.source,Raw.uncons,Raw.fetch,plain,
    Bool.false_and,Bool.false_eq_true,ite_false,enough,plan]
  exact finish m

theorem localOp {k : StmtKind} {i : Nat} {span : Span} {adv : Raw.Advice} {next : Stack}
    (h : Decl p f g sp gp) (is : direct k = true)
    (did : Raw.Full.perform f s k = .ok {data := t,advice := adv}) (ok : Typed p f t)
    (ctrl : Advances p adv (control (.block (⟨k,i,span⟩::code) :: tail) n)
      (control next (n+1)) none) :
    Walk p f obs (atMain (.block (⟨k,i,span⟩::code) :: tail) n s w rs)
      (atMain next (n+1) t w rs) none :=
  .ordinary (simpleAt h.main is did) (frameShape h ok) ctrl

theorem nextOp {k : StmtKind} {i : Nat} {span : Span} (h : Decl p f g sp gp)
    (is : direct k = true) (did : Raw.Full.perform f s k = .ok {data := t}) (ok : Typed p f t)
    (plan : Raw.plan p {} ⟨k,i,span⟩ = .next) (plain : Raw.locking ⟨k,i,span⟩ = false) :
    Walk p f obs (atMain (.block (⟨k,i,span⟩::code) :: tail) n s w rs)
      (atMain (.block code :: tail) (n+1) t w rs) none :=
  localOp h is did ok (advance plan plain (fun _ => rfl))

theorem choose {i site : Nat} {span : Span} {yes no : Raw.Block} {b : Bool}
    (h : Decl p f g sp gp) (ok : Typed p f s) (here : s.locals[i]? = some (bit b)) :
    Walk p f obs (atMain (.block (⟨.If (.Copy i) yes no,site,span⟩::code) :: tail) n s w rs)
      (atMain (.block (if b then yes else no) :: .block code :: tail) (n+1) s w rs) none :=
  localOp h rfl (decideAt f yes no here) ok (advance rfl rfl (fun _ => rfl))

theorem pop (h : Decl p f g sp gp) (ok : Typed p f s) :
    Walk p f obs (atMain (.block [] :: tail) n s w rs) (atMain tail n s w rs) none :=
  .ordinary (a := {}) rfl (frameShape h ok) (fun _ _ => rfl)

theorem top (h : Decl p f g sp gp) (ok : Typed p f s) (flag : Bool) :
    Walk p f obs (atMain (.loop (loop sp) .top flag :: exitStack sp) n s w rs)
      (atMain (atCall sp) (n+1) s w rs) none := by
  let k : Stack := .loop (loop sp) .head false :: exitStack sp
  have enter : Advances p {} (control (.loop (loop sp) .top flag :: exitStack sp) n)
      (control (.block [] :: k) (n+1)) none := by
    intro m room
    have enough : ¬ n+1 > m := by change n < m at room; omega
    simp only [Raw.step,control,Raw.dispatch,Raw.phaseStep,enough,ite_false]
    rfl
  have test : Walk p f obs (atMain k (n+1) s w rs) (atMain (atCall sp) (n+1) s w rs) none :=
    .ordinary (a := {condition := true}) rfl (frameShape h ok) (fun _ _ => rfl)
  exact .thenDo (.ordinary rfl (frameShape h ok) enter) (.thenDo (pop h ok) test)

theorem start (h : Decl p f g sp gp) :
    Walk p f obs (atMain [.block (drawCode sp)] 0 initial w rs)
      (atMain (atCall sp) 3 first w rs) none := by
  let kind := StmtKind.While [] (.Const (.Bool true)) [] [] (body sp) false
  have stmt : Raw.Full.perform f first kind = .ok {data := first} := rfl
  refine .thenDo (nextOp h rfl (setup f) h.first rfl rfl) ?_
  exact .thenDo (localOp h rfl stmt h.first (advance rfl rfl (fun _ => rfl))) (top h h.first true)

theorem host (h : Decl p f g sp gp) (ok : LoopStore s a) (typed : Typed p f s)
    (allowed : Host.Admitted obs (GateRandom.request 1 GateLive.inputs) a r) :
    let b := GateLoop.advance GateLive.inputs a r
    let t := HostLive.write s 1 (some 0) b
    LoopStore t b ∧ Typed p f t ∧ t.locals[1]? = some (number b.status .I64) ∧
      Walk p f obs (atMain (atCall sp) n s w (r::rs))
        (atMain (.block (rest sp) :: inLoop sp) (n+1) t (Host.charge .random w) rs) none := by
  have pre := ok.ready h.toShape
  obtain ⟨ran,preserved,_,one,status,_⟩ := GateLive.round pre ok.one allowed w
  have post := preserved.typed typed
  refine ⟨ok.after one (HostLive.safe pre ran).store,post,status,.host ran (frameShape h post) ?_⟩
  obtain ⟨g,found,noBody⟩ := h.host
  refine advance (op := .next) ?_ rfl (fun _ => rfl)
  simp [GateLive.kind,Raw.plan,Raw.invoke,found,noBody]

theorem again (h : Decl p f g sp gp) (typed : Typed p f s) (here : s.locals[4]? = some (bit false)) :
    Walk p f obs (atMain (atGuard sp) n s w rs)
      (atMain (atCall sp) (n+2) s w rs) none := by
  have next : Walk p f obs (atMain (inLoop sp) (n+1) s w rs)
      (atMain (.loop (loop sp) .top false :: exitStack sp) (n+1) s w rs) none :=
    .ordinary (a := {}) rfl (frameShape h typed) (fun _ _ => rfl)
  unfold atGuard decideExit
  exact .thenDo (choose h typed here) (.thenDo (pop h typed) (.thenDo (pop h typed)
    (.thenDo next (top h typed false))))

theorem breakLoop (h : Decl p f g sp gp) (typed : Typed p f s)
    (here : s.locals[4]? = some (bit true)) :
    Walk p f obs (atMain (atGuard sp) n s w rs)
      (atMain (exitStack sp) (n+2) s w rs) none := by
  have stmt : Raw.Full.perform f s (.Break 0) = .ok {data := s} := rfl
  unfold atGuard decideExit
  exact .thenDo (choose h typed here)
    (localOp h rfl stmt typed (advance rfl rfl (fun _ => rfl)))

end Makoto.S1.GateRaw.Typed
