import HostMutexRun
import HostCellCounterCode

/-! Read a unary bodyless call from the current Core window.
    The current activation, including a suspended caller, determines
    the declaration and the access checks. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

structure Site where
  fid : Nat
  pos : Nat
  dst : Nat
  arg : Schema.Operand

def instruction : Stmt → Option Site
  | ⟨.Call (some d) (.Fn j) [.Value x] [],i,_⟩ => some ⟨j,i,d,x⟩
  | _ => none

def current {obs : Machine.Obs} (q : Node obs) : Option Site := do
  let .block w :: _ := q.ctrl.live.stack | none
  let (stmt,_) ← Raw.machine.fetch w
  instruction stmt

variable {p : Schema.Program} {b : Raw.Budget} {obs : Machine.Obs} {q : Node obs}
    {j : Site} {f g : Func} {i : Nat}

def caller (p : Schema.Program) (b : Raw.Budget) (q : Node obs) (j : Site) :
    Option (Func × Func) := do
  let f ← p.fns[q.ctrl.live.fid]?
  let g ← p.fns[j.fid]?
  guard (q.ctrl.ticks < b.steps && q.ctrl.saved.length < b.depth &&
    q.ctrl.live.fid == q.data.host.calls.live.fid && g.body.isNone &&
    q.ctrl.saved.length == q.data.host.calls.saved.length &&
    !(q.data.host.calls.live.views.contains j.dst) &&
    f.params.length ≤ j.dst && Calls.shape p q.data.host.calls && hole q j.dst)
  return (f,g)

def next (p : Schema.Program) (b : Raw.Budget) (q : Node obs) :=
  (Raw.step Raw.machine p b {} q.ctrl).state

structure Fetched (q : Node obs) (j : Site) : Prop where
  reads : ∃ w tail loc after, q.ctrl.live.stack = .block w :: tail ∧
    Raw.machine.fetch w = some (⟨.Call (some j.dst) (.Fn j.fid) [.Value j.arg] [],
      j.pos,loc⟩,after)
  site : place Raw.machine q.ctrl.live.stack = j.pos

theorem fetched (ok : current q = some j) : Fetched q j := by
  unfold current at ok
  split at ok <;> try contradiction
  rename_i w k top
  obtain ⟨⟨stmt,after⟩,found,hit⟩ := Option.bind_eq_some_iff.mp ok
  change instruction stmt = some j at hit
  unfold instruction at hit
  split at hit <;> try contradiction
  cases hit
  refine ⟨⟨w,k,_,after,top,found⟩,?_⟩
  simp [place,top,found]

structure Called (p : Schema.Program) (b : Raw.Budget) (q : Node obs) (j : Site)
    (f g : Func) : Prop extends Fetched q j where
  here : p.fns[q.data.host.calls.live.fid]? = some f
  target : p.fns[j.fid]? = some g
  bodyless : g.body = none
  valid : Calls.shape p q.data.host.calls = true
  free : hole q j.dst = true
  room : q.ctrl.ticks < b.steps
  depth : q.ctrl.saved.length < b.depth
  aligned : q.ctrl.saved.length = q.data.host.calls.saved.length
  localSlot : f.params.length ≤ j.dst
  writable : j.dst ∉ q.data.host.calls.live.views
  runs : (Raw.step Raw.machine p b {} q.ctrl).status = .running
  tick : (next p b q).ticks = q.ctrl.ticks+1
  stack : (next p b q).saved = q.ctrl.saved
  active : (next p b q).live.fid = q.data.host.calls.live.fid

theorem called (read : current q = some j) (ok : caller p b q j = some (f,g)) :
    Called p b q j f g := by
  simp only [caller,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,Option.isNone_iff_eq_none,Bool.not_eq_true'] at ok
  obtain ⟨_,here,_,target,_,⟨⟨⟨⟨⟨⟨⟨⟨room,depth⟩,who⟩,body⟩,saved⟩,write⟩,slot⟩,shape⟩,empty⟩,rfl,rfl⟩ := ok
  have seen := fetched read
  obtain ⟨w,tail,loc,after,top,found⟩ := seen.reads
  rw [who] at here
  refine ⟨seen,here,target,body,shape,empty,room,depth,saved,slot,
    by simpa using write,?_,?_,?_,?_⟩ <;>
    simp [next,Static.fetched' top found room (adv := {}) rfl,Raw.plan,Raw.invoke,target,
      body,Raw.act,who]

#print axioms fetched
#print axioms called

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
