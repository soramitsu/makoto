import HostMixedRefusedProof

/-! Stop at the ordinary accept point, before its first descriptor
    or error is read. The same two installations support both paths. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 8192

namespace Startup.Offset
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Tasks.Transport (Agrees action)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {b : Raw.Budget}
    {q u : Mutex.Start} {k n : Nat} {o : Heap.Oracle} {m d : Mutex.Machine}
    {a : HostBox.Request emptyObs} {s : Clock.Setup} {worker : Raw.Budget}

namespace Answers
variable {r : Mutex.Table} {o u : Heap.Oracle} {i tag : Nat} {w : Wrap}
    {start x z : PoolState emptyObs} {rest : Mutex.Machine}

namespace Prefix
variable {minimum slice extra : Nat} {base : Drivers} {pick : Profiles.Policy}

section
structure Start where
  initial : Mutex.Start
  middle : Mutex.Start
  parent : Mutex.Start
  mu : Raw.Full.Value
  count : Raw.Full.Value

def Start.table (x : Start) : Mutex.Table :=
  Clock.installed (Clock.installed (Clock.pool x.initial) ⟨.mutex,2,x.mu⟩ x.middle)
    ⟨.atomic,3,x.count⟩ x.parent

def beforeAccept (p : Schema.Program) (a : HostBox.Request emptyObs) : Option Start := do
  let b := recap a 38
  let .handoff q := Dispatch.start p b | none
  let some (⟨.mutex,2,mu⟩,v) := Clock.install p b q 1 .mutex | none
  let some (⟨.atomic,3,count⟩,w) := Clock.install p b v 2 .atomic | none
  guard (q.ctrl.ticks == 28 && v.ctrl.ticks == 33 && w.ctrl.ticks == 38 &&
    w.ctrl.live.fid == 10 && w.data.next == a.next+2)
  guard ((current w).isNone && (w.aux 9).isNone && (w.aux 14).isNone)
  let some (.shared (.mutex 1)) := w.aux 12 | none
  let some (.shared (.atomic 2)) := w.aux 17 | none
  return ⟨q,v,w,mu,count⟩

structure Checked (p : Schema.Program) (a : HostBox.Request emptyObs) (x : Start) : Prop where
  start : Dispatch.start p (recap a 38) = .handoff x.initial
  first : Clock.install p (recap a 38) x.initial 1 .mutex = some (⟨.mutex,2,x.mu⟩,x.middle)
  second : Clock.install p (recap a 38) x.middle 2 .atomic = some (⟨.atomic,3,x.count⟩,x.parent)
  ticks : x.initial.ctrl.ticks = 28 ∧ x.middle.ctrl.ticks = 33 ∧ x.parent.ctrl.ticks = 38
  parent : x.parent.ctrl.live.fid = 10 ∧ x.parent.data.next = a.next+2
  clear : current x.parent = none ∧ x.parent.aux 9 = none ∧ x.parent.aux 14 = none
  held : x.parent.aux 12 = some (.shared (.mutex 1)) ∧ x.parent.aux 17 = some (.shared (.atomic 2))

variable {x : Start}

theorem checked (ok : beforeAccept p a = some x) : Checked p a x := by
  simp only [beforeAccept] at ok
  split at ok <;> try contradiction
  rename_i q hand
  split at ok <;> try contradiction
  rename_i mu v first
  split at ok <;> try contradiction
  rename_i count w second
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,
    beq_iff_eq,Option.isNone_iff_eq_none] at ok
  obtain ⟨_,⟨⟨⟨⟨t0,t1⟩,t2⟩,id⟩,cursor⟩,_,⟨⟨clear,l⟩,r⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i left
  split at ok <;> try contradiction
  rename_i right
  cases ok
  exact ⟨hand,first,second,⟨t0,t1,t2⟩,⟨id,cursor⟩,⟨clear,l,r⟩,⟨left,right⟩⟩

theorem Checked.recorded (h : Checked p a x) : beforeAccept p a = some x := by
  simp [beforeAccept,h.start,h.first,h.second,h.ticks.1,h.ticks.2.1,h.ticks.2.2,
    h.parent.1,h.parent.2,h.clear.1,h.clear.2.1,h.clear.2.2,h.held.1,h.held.2,guard]

def truncate (s : Clock.Setup) : Start := ⟨s.initial,s.middle,s.parent,s.mu,s.count⟩

theorem eligible (h : Clock.Ready bs p a s) : Checked p a (truncate s) :=
  ⟨h.start,h.first,h.second,h.ticks,h.parent,h.clear,h.held⟩

#print axioms checked
#print axioms Checked.recorded
#print axioms eligible
end

/-! Recover the exact granted positions and rights frames even
    for a tape where the first accept will fail. -/

section
variable {x : Start}

theorem Checked.firstStage (h : Checked p a x) : Staged x.initial .mutex := by
  obtain ⟨_,_,_,opening⟩ := Dispatch.handoff.mp h.start
  have empty := opening.arrived.1.blank
  exact ⟨fun i hit => by simp [empty] at hit,fun i => by simp [empty,staging]⟩

theorem Checked.secondStage (h : Checked p a x) : Staged x.middle .atomic := by
  have ok := h.first
  simp only [Clock.install,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true] at ok
  obtain ⟨req,made,w,wrap,_,⟨⟨_,sel⟩,_⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i result pass
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,same,rfl⟩ := ok
  exact inherited h.firstStage made (congrArg Tasks.Cell.kind same) wrap sel pass

theorem Checked.indices (h : Checked p a x) :
    x.initial.data.next = a.next ∧ x.middle.data.next = a.next+1 := by
  have one := consumed h.first
  have two := consumed h.second
  have final := h.parent.2
  omega

theorem Checked.granted (h : Checked p a x) :
    a.oracle a.next = true ∧ a.oracle (a.next+1) = true := by
  obtain ⟨first,second⟩ := h.indices
  rw [← first,show x.initial.data.next + 1 = x.middle.data.next by omega]
  exact ⟨allocation (a := recap a 38) h.first h.firstStage,allocation (a := recap a 38) h.second h.secondStage⟩

theorem Checked.unrestricted (h : Checked p a x) (room : 38 ≤ minimum)
    (slice : Nat) (worker : Raw.Budget) :
    let m := Clock.renew p a minimum slice worker
    threshold p a.budget.depth a.oracle m 7 (Clock.pool x.initial) x.initial = none := by
  let m := Clock.renew p a minimum slice worker
  let t := Clock.installed (Clock.pool x.initial) ⟨.mutex,2,x.mu⟩ x.middle
  have one := unrestrictedTriple (r := Clock.pool x.initial) (a := a) (kind := .mutex)
    h.first h.firstStage room (by rw [h.ticks.1];omega) 4 slice worker
  have two := unrestrictedTriple (r := t) (a := a) (kind := .atomic)
    h.second h.secondStage room (by rw [h.ticks.2.1];omega) 1 slice worker
  have last : threshold p a.budget.depth a.oracle m 1 x.table x.parent = none := by
    rw [threshold,unasked h.clear.1]
    cases m.dispatch x.parent <;> rfl
  exact one.trans (two.trans last)

#print axioms Checked.firstStage
#print axioms Checked.secondStage
#print axioms Checked.indices
#print axioms Checked.granted
#print axioms Checked.unrestricted
end

end Prefix
end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
