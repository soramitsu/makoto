import HostTaskPositiveCompare
import EchoWake

/-! Validate the no-deadline park on the actual comparison branch.
    The Core switch precedes any assignment of the result. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start generic)
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {q v w u : Start}
    {xs : List Nat} {n : Nat} {x : Int}
variable {t r g : Start} {a : Limit}

abbrev Ctrl := Raw.Config Raw.Window

def declaration (p : Schema.Program) : Bool :=
  (p.fns[10]?).any (fun f => EchoShared.localTypes f [(48,.Int .I64)]) &&
  (p.fns[37]?).any fun g => g.body.isNone && (match g.intrinsic,g.params with
    | some (.Sync .TaskPark),[⟨0,.Value⟩] => true
    | _,_ => false) && ThreadQuestions.signature g (.Sync .TaskPark)

def branch (u : Start) (done : Bool) : Option Limit := do
  guard (active u && blocked u done)
  let a ← reached u
  let x ← loadedAt u
  guard (done == decide (x ≥ a.count) && (store u).locals[47]? == some (bit done))
  return a

def yieldAt (p : Schema.Program) (b : Raw.Budget) (u : Start) :=
  Raw.step Raw.machine p b {switches := true} u.ctrl

def park (p : Schema.Program) (b : Raw.Budget) (u : Start) : Option Ctrl := do
  guard ((branch u false).isSome && declaration p && canWrite u 48 && !spent Raw.machine b u.ctrl)
  let e := yieldAt p b u
  guard (e.status == .switched && e.state.ticks == u.ctrl.ticks + 1)
  return e.state

variable {done : Bool} {c : Ctrl}

structure Selected (u : Start) (done : Bool) (a : Limit) : Prop where
  on : active u = true
  met : Met u a
  word : ∃ x, (store u).locals[46]? = some (EchoCounter.word x) ∧
    0 ≤ x ∧ x < 2^64 ∧ done = decide (x ≥ a.count)
  flag : (store u).locals[47]? = some (bit done)
  site : ∃ w rest loc next, u.ctrl.live.stack = .block w :: rest ∧
    Raw.machine.fetch w = some (⟨(target done).2,(target done).1,loc⟩,next)

theorem selected (ok : branch u done = some a) : Selected u done a := by
  simp only [branch,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨_,⟨on,site⟩,a,bound,x,read,_,⟨answer,flag⟩,rfl⟩ := ok
  obtain ⟨old,lo,hi⟩ := polled read
  refine ⟨on,met bound,⟨x,old,lo,hi,answer⟩,flag,?_⟩
  unfold blocked at site
  split at site <;> try contradiction
  rename_i w rest stack
  split at site <;> try contradiction
  all_goals exact ⟨w,rest,_,_,stack,by assumption⟩

structure Switched (p : Schema.Program) (b : Raw.Budget) (u : Start) (c : Ctrl) : Prop where
  choice : ∃ a, Selected u false a
  decl : ∃ g, p.fns[37]? = some g ∧ g.body = none ∧
    g.intrinsic = some (.Sync .TaskPark) ∧ ThreadQuestions.signature g (.Sync .TaskPark) = true
  free : EchoCounter.writable (store u) 48 ∧ u.aux 48 = none
  room : spent Raw.machine b u.ctrl = false
  event : (yieldAt p b u).status = .switched
  next : (yieldAt p b u).state = c
  time : c.ticks = u.ctrl.ticks + 1

theorem switched (ok : park p b u = some c) : Switched p b u c := by
  simp only [park,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Bool.and_eq_true,beq_iff_eq,
    Option.isSome_iff_exists,Bool.not_eq_true'] at ok
  obtain ⟨_,⟨⟨⟨⟨a,found⟩,tag⟩,free⟩,room⟩,_,⟨event,time⟩,rfl⟩ := ok
  refine ⟨⟨a,selected found⟩,?_,writable free,room,event,rfl,time⟩
  simp only [declaration,Option.any_eq_true,Bool.and_eq_true,Option.isNone_iff_eq_none] at tag
  obtain ⟨_,g,slot,⟨body,sync⟩,sign⟩ := tag
  split at sync <;> try contradiction
  exact ⟨g,slot,body,by assumption,sign⟩

#print axioms selected
#print axioms switched

end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
