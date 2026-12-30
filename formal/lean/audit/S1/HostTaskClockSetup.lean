import HostTaskClockCell

/-! Check the decoded parent through both allocations once at 38
    steps. Keep both registry entries, handoff, moved handles, cursor,
    and every selected ordinary site. Reuse it on all longer clocks. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {q : Mutex.Start} {d : Request}
    {rest : Mutex.Machine} {why : Raw.Full.Fault} {drivers : Drivers}

open Mutex.Accept
open Relay.Entry.Socket (decidePath)

structure Setup where
  initial : Mutex.Start
  middle : Mutex.Start
  parent : Mutex.Start
  launch : Mutex.Start
  mu : Raw.Full.Value
  count : Raw.Full.Value

def Setup.table (s : Setup) : Mutex.Table :=
  installed (installed (pool s.initial) ⟨.mutex,2,s.mu⟩ s.middle) ⟨.atomic,3,s.count⟩ s.parent

def sites := setupSites ++ acceptSites

def setup (bs : List UInt8) (a : HostBox.Request emptyObs) : Option (Schema.Program × Setup) := do
  let p ← EchoLock.decode bs
  guard (a.fid == 10 && a.budget.depth == root.budget.depth)
  let b := recap a 38
  let .handoff q := Dispatch.start p b | none
  let some (⟨.mutex,2,mu⟩,m) := install p b q 1 .mutex | none
  let some (⟨.atomic,3,count⟩,u) := install p b m 2 .atomic | none
  guard (q.ctrl.ticks == 28 && m.ctrl.ticks == 33 && u.ctrl.ticks == 38 &&
    u.ctrl.live.fid == 10 && u.data.next == a.next+2)
  guard ((current u).isNone && (u.aux 9).isNone && (u.aux 14).isNone)
  let some (.shared (.mutex 1)) := u.aux 12 | none
  let some (.shared (.atomic 2)) := u.aux 17 | none
  let f ← p.fns[10]?
  let some (xs,v,.grant ..) := decidePath p f u | none
  guard (xs == sites && v.ctrl.ticks == 57 && sharedCopy v)
  return (p,⟨q,m,u,v,mu,count⟩)

structure Ready (bs : List UInt8) (p : Schema.Program) (a : HostBox.Request emptyObs)
    (s : Setup) : Prop where
  decoded : Raw.decodeAll bs = some p
  entry : a.fid = 10
  depth : a.budget.depth = root.budget.depth
  start : Dispatch.start p (recap a 38) = .handoff s.initial
  first : install p (recap a 38) s.initial 1 .mutex = some (⟨.mutex,2,s.mu⟩,s.middle)
  second : install p (recap a 38) s.middle 2 .atomic = some (⟨.atomic,3,s.count⟩,s.parent)
  ticks : s.initial.ctrl.ticks = 28 ∧ s.middle.ctrl.ticks = 33 ∧ s.parent.ctrl.ticks = 38
  parent : s.parent.ctrl.live.fid = 10 ∧ s.parent.data.next = a.next+2
  clear : current s.parent = none ∧ s.parent.aux 9 = none ∧ s.parent.aux 14 = none
  held : s.parent.aux 12 = some (.shared (.mutex 1)) ∧ s.parent.aux 17 = some (.shared (.atomic 2))
  selected : ∃ f x y, p.fns[10]? = some f ∧
    decidePath p f s.parent = some (sites,s.launch,.grant x y)
  cost : s.launch.ctrl.ticks = 57
  copy : sharedCopy s.launch = true

variable {a : HostBox.Request emptyObs} {s : Setup} {n : Nat}

theorem ready (ok : setup bs a = some (p,s)) : Ready bs p a s := by
  simp only [setup,EchoLock.decodeExact,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none,Option.pure_def] at ok
  obtain ⟨prog,dec,_,⟨fid,depth⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i q hand
  split at ok <;> try contradiction
  rename_i mu m first
  split at ok <;> try contradiction
  rename_i count u second
  simp only [Option.bind_eq_some_iff,Calls.guarded] at ok
  obtain ⟨_,⟨⟨⟨⟨t0,t1⟩,t2⟩,parent⟩,cursor⟩,_,⟨⟨no,empty9⟩,empty14⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i left
  split at ok <;> try contradiction
  rename_i right
  simp only [Option.bind_eq_some_iff] at ok
  obtain ⟨f,slot,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i xs v x y hit
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,⟨⟨rfl,cost⟩,copy⟩,rfl,rfl⟩ := ok
  exact ⟨dec,fid,depth,hand,first,second,⟨t0,t1,t2⟩,⟨parent,cursor⟩,⟨no,empty9,empty14⟩,
    ⟨left,right⟩,⟨f,x,y,slot,hit⟩,cost,copy⟩

theorem Ready.admission (h : Ready bs p a s) (le : 38 ≤ n) :
    Admission p (recap a n) s.parent s.launch := by
  obtain ⟨f,x,y,slot,hit⟩ := h.selected
  refine ⟨?_,h.depth,?_,?_,?_,h.clear.2.1,h.clear.2.2⟩
  · simp [Growth.admission,h.parent.1,h.ticks.2.2,slot,hit,show sites ≠ [] by decide,guard]
  · rw [h.ticks.2.2]
    exact le
  · simp [make,h.clear.1]
  simp [wrapper,h.clear.1]

#print axioms ready
#print axioms Ready.admission
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
