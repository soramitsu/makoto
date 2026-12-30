import HostTaskCycleDetach

/-! A second denial must replace the previous counter receipt.
    Permit either a vacant destination or two equal unowned
    scalar copies. The live atomic word is read by Fire. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Mutex (Start generic)
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
variable {p : Schema.Program} {f : Func} {b big : Raw.Budget}
    {q u w : Start} {m : Driver emptyObs} {o : Heap.Oracle}
    {j : Post.Task} {stop final : Post.Config} {ops : List Nat}

open Worker.Joint.Single (cells)

open Again
namespace Cycle
variable {x : Int} {c t : Start} {worker : Raw.Budget} {r : Mutex.Table}


def vacantWord (q : Start) : Bool :=
  let s := store q
  (q.aux 42).isNone && (q.aux 43).isNone && s.tickets.isEmpty &&
    match s.locals[42]? with
    | some (Raw.Full.Value.node .hole []) => s.locals[43]? == some Raw.Full.empty
    | some (Raw.Full.Value.node (.number x .U64) []) => Raw.Data.inRange .U64 x &&
        s.locals[43]? == some (number x .U64)
    | _ => false

def recharge (p : Schema.Program) (b : Raw.Budget) (q : Start) : Option Increment := do
  let u ← Again.ordinary b p [61,62] q
  let some (.shared (.atomic 2)) := u.aux 17 | none
  guard (EchoCounter.accepts p && vacantWord u)
  let .block w :: _ := u.ctrl.live.stack | none
  let (stmt,_) ← Raw.machine.fetch w
  let some .failed := EchoCounter.recognize stmt | none
  let e := Raw.step Raw.machine p b {} u.ctrl
  guard (e.status == .running && e.state.ticks == u.ctrl.ticks + 1)
  return ⟨u,e.state⟩

structure Charge (p : Schema.Program) (b : Raw.Budget) (q : Start) (d : Increment) : Prop where
  closed : Moved b p [61,62] q d.here
  cell : d.here.aux 17 = some (.shared (.atomic 2))
  checked : EchoCounter.accepts p = true
  free : vacantWord d.here = true
  statement : ∃ w k stmt next, d.here.ctrl.live.stack = .block w :: k ∧
    Raw.machine.fetch w = some (stmt,next) ∧ EchoCounter.recognize stmt = some .failed
  running : (Raw.step Raw.machine p b {} d.here.ctrl).status = .running
  cursor : d.after = (Raw.step Raw.machine p b {} d.here.ctrl).state
  time : d.after.ticks = d.here.ctrl.ticks + 1

variable {d : Increment}

theorem charged (ok : recharge p b q = some d) : Charge p b q d := by
  simp only [recharge,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨u,ran,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i held
  simp only [Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true] at ok
  obtain ⟨_,⟨checked,free⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i w k stack
  obtain ⟨⟨stmt,next⟩,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i counter
  simp only [Option.bind_eq_some_iff,Calls.guarded,beq_iff_eq,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,⟨go,time⟩,rfl⟩ := ok
  exact ⟨Again.moved ran,held,checked,free,⟨w,k,stmt,next,stack,hit,counter⟩,go,rfl,time⟩

theorem Charge.progress (path : Charge p b q d) :
    Passage p b q.ctrl d.after := by
  apply (path.closed.passage (by simp)).join
  rw [path.cursor]
  exact .one (by rw [path.running];rfl)

theorem Charge.writable (h : Charge p b q d) :
    let u := d.here
    let s := store u
    u.aux 42 = none ∧ u.aux 43 = none ∧ s.tickets = [] ∧
    ((s.locals[42]? = some Raw.Full.empty ∧ s.locals[43]? = some Raw.Full.empty) ∨
      (∃ x, Raw.Data.inRange .U64 x = true ∧ s.locals[42]? = some (number x .U64) ∧
        s.locals[43]? = some (number x .U64))) := by
  have clean := h.free
  simp only [vacantWord,Bool.and_eq_true,Option.isNone_iff_eq_none,List.isEmpty_iff] at clean
  obtain ⟨⟨⟨a,b⟩,clear⟩,rest⟩ := clean
  refine ⟨a,b,clear,?_⟩
  split at rest <;> try contradiction
  · exact .inl ⟨by assumption,beq_iff_eq.mp rest⟩
  obtain ⟨valid,same⟩ := Bool.and_eq_true_iff.mp rest
  exact .inr ⟨_,valid,by assumption,beq_iff_eq.mp same⟩

#print axioms charged
#print axioms Charge.progress
#print axioms Charge.writable
end Cycle
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
