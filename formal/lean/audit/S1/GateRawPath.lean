import GateRawStore

/-! A finite execution prefix. Every edge uses Raw.step with its actual
    source cursor and the same fixed depth of two. Ordinary data answers
    come from effectAt. Only site 2 of draw can consume a host reply.
    A nil path stops before the next instruction, without treating exhaustion
    of the external stream as a successful return. -/
namespace Makoto.S1.GateRaw
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

abbrev Cursor := Raw.Config Raw.Block
abbrev Stack := Raw.Spine Raw.Block
abbrev Obs := Host.Observe HostLive.Inputs
abbrev Replies := List Host.Reply
abbrev World := Effects.World
abbrev Answer := Option Raw.Full.Value

structure Node where
  control : Cursor
  memory : Calls.State
  world : World
  stream : Replies

def control (k : Stack) (n : Nat) : Cursor := ⟨⟨5,k,false,false⟩,[],n⟩
def atMain (k : Stack) (n : Nat) (s : Store) (w : World) (rs : Replies) : Node :=
  ⟨control k n,frame s,w,rs⟩

def status : Answer → Raw.Status
  | none => .running
  | some _ => .returned

def Advances (p : Schema.Program) (a : Raw.Advice) (c d : Cursor) (v : Answer) : Prop :=
  ∀ n, c.ticks < n →
    let e := Raw.step Raw.source p ⟨n,2⟩ a c
    (e.status,e.state) = (status v,d)

inductive Path (p : Schema.Program) (f : Func) (obs : Obs) : Node → Node → Answer → Prop
  | idle (c : Node) : Path p f obs c c none
  | ordinary {c d : Cursor} {s t : Calls.State} {a : Raw.Advice} {v : Answer}
      {w : World} {rs : Replies}
      (effect : effectAt Raw.source Calls.engine p f s c.live.stack =
        .ok {data := t,advice := a,result := v})
      (control : Advances p a c d v) :
      Path p f obs ⟨c,s,w,rs⟩ ⟨d,t,w,rs⟩ v
  | host {sp : Span} {code : Raw.Block} {tail : Stack} {n : Nat}
      {s t : Store} {w u : World} {r : Host.Reply} {rs : Replies} {d : Cursor}
      (effect : HostLive.step p f GateLive.kind obs s w r = some (t,u))
      (controlStep : Advances p {} (control (.block (⟨GateLive.kind,2,sp⟩ :: code) :: tail) n) d none) :
      Path p f obs (atMain (.block (⟨GateLive.kind,2,sp⟩ :: code) :: tail) n s w (r::rs))
        ⟨d,frame t,u,rs⟩ none
  | thenDo {c d e : Node} {v : Answer} (first : Path p f obs c d none)
      (last : Path p f obs d e v) : Path p f obs c e v

variable {p : Schema.Program} {f g : Func} {sp gp : Spans} {c d : Node}
  {obs : Obs} {v : Answer} {s t : Store} {w : World} {rs : Replies} {n : Nat}

private theorem glue {cur : Cursor} {a b : List Raw.Advice} {m : Nat} {end' : Cursor}
    (first : Raw.run Raw.source p ⟨m,2⟩ cur a = (.running,end')) :
    Raw.run Raw.source p ⟨m,2⟩ cur (a ++ b) = Raw.run Raw.source p ⟨m,2⟩ end' b := by
  induction a generalizing cur with
  | nil => simp [Raw.run] at first; rw [first]; rfl
  | cons x xs ih =>
    rw [List.cons_append,Raw.run]
    rw [Raw.run] at first
    split at first
    · rename_i pass
      rw [if_pos pass]
      exact ih first
    · rename_i blocked
      have stat := congrArg Prod.fst first
      simp only at stat
      rw [stat] at blocked
      contradiction

/-- All edges replay together with one finite step bound. In particular
    the branch choices do not depend on increasing fuel between steps. -/
theorem Path.replay (path : Path p f obs c d v) :
    ∃ (as : List Raw.Advice) (bound : Nat), ∀ n, bound ≤ n →
      Raw.run Raw.source p ⟨n,2⟩ c.control as = (status v,d.control) := by
  induction path with
  | idle => exact ⟨[],0,fun _ _ => rfl⟩
  | @ordinary c d s t a v w rs effect step =>
    refine ⟨[a],c.ticks+1,fun n room => ?_⟩
    have e := step n room
    have st := congrArg Prod.fst e
    have next := congrArg Prod.snd e
    dsimp only at st next ⊢
    rw [Raw.run,st,next]
    cases v <;> rfl
  | @host sp code tail n s t w u r rs d effect step =>
    refine ⟨[{}],n+1,fun m room => ?_⟩
    have e := step m room
    have st := congrArg Prod.fst e
    have next := congrArg Prod.snd e
    dsimp only [atMain] at st next ⊢
    rw [Raw.run,st,next]
    rfl
  | thenDo _ _ left right =>
    obtain ⟨a,l,first⟩ := left
    obtain ⟨b,r,last⟩ := right
    refine ⟨a ++ b,max l r,fun n room => ?_⟩
    exact (glue (first n (Nat.le_trans (Nat.le_max_left _ _) room))).trans
      (last n (Nat.le_trans (Nat.le_max_right _ _) room))

/-- Bridge for the local instructions that advance without branching. -/
theorem localNext {k : StmtKind} {i : Nat} {span : Span} {tail : Stack} {code : Raw.Block}
    (h : Shape p f g sp gp)
    (is : direct k = true) (did : Raw.Full.perform f s k = .ok {data := t})
    (next : Raw.plan p {} ⟨k,i,span⟩ = .next) (plain : Raw.locking ⟨k,i,span⟩ = false) :
    Path p f obs (atMain (.block (⟨k,i,span⟩::code) :: tail) n s w rs)
      (atMain (.block code :: tail) (n+1) t w rs) none := by
  refine .ordinary (simpleAt h.main is did) ?_
  intro m room
  have enough : ¬ n+1 > m := by change n < m at room; omega
  simp only [Raw.step,control,Raw.dispatch,Raw.source,Raw.uncons,Raw.fetch,plain,
    Bool.false_and,Bool.false_eq_true,ite_false,enough,next]
  rfl

theorem branchAt {i site : Nat} {span : Span} {tail : Stack} {code yes no : Raw.Block} {b : Bool}
    (h : Shape p f g sp gp) (here : s.locals[i]? = some (bit b)) :
    Path p f obs (atMain (.block (⟨.If (.Copy i) yes no,site,span⟩::code) :: tail) n s w rs)
      (atMain (.block (if b then yes else no) :: .block code :: tail) (n+1) s w rs) none := by
  refine .ordinary (simpleAt h.main rfl (decideAt f yes no here)) ?_
  intro m room
  have enough : ¬ n+1 > m := by change n < m at room; omega
  simp only [Raw.step,control,Raw.dispatch,Raw.source,Raw.uncons,Raw.fetch,Raw.locking,
    Bool.false_and,Bool.false_eq_true,ite_false,enough]
  rfl

theorem pop {tail : Stack} :
    Path p f obs (atMain (.block [] :: tail) n s w rs) (atMain tail n s w rs) none := by
  exact .ordinary (a := {}) rfl (fun _ _ => rfl)

end Makoto.S1.GateRaw
