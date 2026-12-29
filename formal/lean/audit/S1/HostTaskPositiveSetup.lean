import HostTaskRetryReader
import EchoParentCheck
import HostHeapQuiet

/-! A positive limit takes task_current, then installs the main task
    as the wake target. The call and both ordinary paths use one clock
    starting at the actual site 25 cursor, after environment parsing. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start generic)
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {q v w u : Start}
    {xs : List Nat} {n : Nat} {x : Int}

def mainScheduler : Sync.Scheduler := ⟨.linuxWindows,0,1,{},fun _ => none⟩

def header (q : Start) : Bool := match q.ctrl.live.stack with
  | [.loop l .top true,.block w] => l.site == 32 && w.pc == 22
  | _ => false

def active (q : Start) :=
  q.ctrl.live.fid == 10 && q.data.host.calls.live.fid == 10 &&
    q.ctrl.saved.isEmpty && q.data.host.calls.saved.isEmpty &&
    q.data.host.calls.live.views.isEmpty && q.data.host.calls.live.back.isEmpty &&
    !q.ctrl.live.unlock && !q.ctrl.live.waited && vacant q.data

def limit (q : Start) : Option Int := do
  let some (Raw.Full.Value.node (.number x .U64) []) := (store q).locals[3]? | none
  guard (decide (0 < x ∧ x < 2^64))
  return x

def firstCall (q : Start) : Bool :=
  match q.ctrl.live.stack with
  | .block w :: _ =>
    match Raw.machine.fetch w with
    | some (⟨.Call (some 20) (.Fn 35) [] [],28,_⟩,_) => true
    | _ => false
  | _ => false

def identify (p : Schema.Program) (b : Raw.Budget) (q : Start) : Option Start := do
  guard (EchoParent.current p && active q && firstCall q && hole q 20 &&
    !spent Raw.machine b q.ctrl)
  let (_, .returned (.num .u64 i)) := Sync.run mainScheduler .taskCurrent | none
  let t ← Raw.Full.assign (store q) ⟨20,[]⟩ (number i .U64)
  let e := Raw.step Raw.machine p b {} q.ctrl
  guard (e.status == .running)
  let w := Mutex.movedTo q e.state t
  guard (active w && Calls.shape p w.data.host.calls &&
    (store w).locals[20]? == some (number 1 .U64))
  return w

def steps (b : Raw.Budget) (p : Schema.Program) (f : Func) : List Nat → Start → Option Start
  | [],q => some q
  | i::xs,q => do
    guard (!HostReserve.VC.atTop Raw.machine (Machine.marked p) q.ctrl.live.stack)
    let v ← runPathAt b p f [i] q
    steps b p f xs v

def clock (depth : Nat) (q : Start) : Raw.Budget := ⟨q.ctrl.ticks+7,depth⟩

def installed (q : Start) (x : Int) :=
  active q && header q &&
    (store q).locals[3]? == some (number x .U64) &&
    (store q).locals[18]? == some (bit false) &&
    (store q).locals[19]? == some (number 1 .U64) &&
    (store q).locals[20]? == some (number 1 .U64) &&
    (store q).locals[21]? == some (number 1 .U64) &&
    (store q).locals[22]? == some (number 0 .U64)

def setup (p : Schema.Program) (depth : Nat) (q : Start) : Option Start := do
  guard (p.entry == some 10 && active q)
  let f ← p.fns[10]?
  let x ← limit q
  let b := clock depth q
  let v ← steps b p f [25,26] q
  let w ← identify p b v
  let u ← steps b p f [29,0,30,31,32] w
  guard (installed u x && u.ctrl.ticks == b.steps)
  return u

theorem positive (ok : limit q = some x) :
    (store q).locals[3]? = some (number x .U64) ∧ 0 < x ∧ x < 2^64 := by
  unfold limit at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,decide_eq_true_eq] at ok
  obtain ⟨_,bounds,rfl⟩ := ok
  exact ⟨by assumption,bounds⟩

theorem vacantOf (h : active q = true) : vacant q.data = true :=
  (Bool.and_eq_true _ _ |>.mp h).2

#print axioms positive
#print axioms vacantOf

end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
