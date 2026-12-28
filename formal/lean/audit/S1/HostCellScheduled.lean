import HostCellService
import HostEchoChild

/-! The scalar arguments and both handles come from the evaluated
    request. Both launch branches share a single scheduler and use
    the same allocation history and admitted host replies. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def materialize (p : Schema.Program) (source : Start) (a : HostSpawn.Request) :
    Option Start := do
  let some (.scalar (.num .i64 x)) := a.entry 0 | none
  let some (.scalar (.num .u64 y)) := a.entry 3 | none
  let some (.shared (.mutex m)) := a.entry 1 | none
  let some (.shared (.atomic n)) := a.entry 2 | none
  let [mu,atom] := a.copies | none
  guard (a.tag == 14 && a.dst == 35 && m == cells.mutexId && n == cells.counterId &&
    HostSpawn.same mu cells.mu && HostSpawn.same atom cells.atom)
  Child.spawn p root.budget source cells x y

def locateAt (p : Schema.Program) (o : Heap.Oracle) (q : Start) : Option (Start × Start) := do
  let (next,a) ← prepare p o q
  let child ← materialize p next a
  return (next,child)

def inspect (p : Schema.Program) : Option (Chain × Start × Start × Start × Start) := do
  let (s,header,q) ← Accept.verify p
  guard (starts p (s.success grant) && Goal.EchoStart.verify p)
  let z ← checkPath p q
  let child ← Child.spawn p root.budget z cells 1 0
  return (s,header,q,z,child)

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle} {header launch z child : Start}
  {f : Func} {out : Goal.Out}

theorem Arrived.locate [Goal.Meaning] (a : Arrived p s header launch o)
    (check : EchoParent.Launch.inspect p = some (f,out))
    (path : checkPath p launch = some z)
    (newChild : Child.spawn p root.budget z cells 1 0 = some child) :
    locateAt p o launch = some (z,child) := by
  have made : materialize p z request54 = some child := newChild
  simp [locateAt,a.prepared check path,made]

structure Scheduled (p : Schema.Program) (o : Heap.Oracle) (s : Chain)
    (header launch z child : Start) : Prop where
  approach : Arrived p s header launch o
  actual : locateAt p o launch = some (z,child)
  checked : Visits p root.budget launch EchoShared.launch z
  worker : Child.spawn p root.budget z cells 1 0 = some child
  control : z.ctrl.ticks = 62
  selected : ∀ yes, let r := resultPool (incoming s o launch) z child yes
    let j := if yes then some 2 else none
    Tasks.Reachable (combined p o (rest p (locateAt p o))) (.running s.firstPool) (.running r) ∧
    r.cells = (s.finished o).cells ∧
    r.tasks.read 1 = some (.live 10 (back z j)) ∧
    r.tasks.read 2 = (if yes then some (.live 14 child) else none) ∧
    r.tasks.next = (if yes then 3 else 2) ∧
    Separate (back z j) ∧ (back z j).data = launch.data ∧
    (back z j).aux 35 = some (HostSpawn.answer j) ∧
    ∀ i, i ≠ 35 → (back z j).aux i = fixed i

theorem scheduled [Goal.Meaning] (ok : inspect p = some (s,header,launch,z,child))
    (check : EchoParent.Launch.inspect p = some (f,out)) (one : o 0 = true) (two : o 1 = true) :
    Scheduled p o s header launch z child := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists,Bool.and_eq_true] at ok
  obtain ⟨s,h,q,replay,_,⟨go,_⟩,_,path,_,newChild,rfl,rfl,rfl,rfl,rfl⟩ := ok
  have a := reached replay o one two
  have done := a.locate check path newChild
  have received := replay
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,a.joined,
    Option.some.injEq,Option.pure_def,Prod.mk.injEq] at received
  obtain ⟨_,rfl,_,trace,_,eq⟩ := received
  rw [eq] at trace
  obtain ⟨visit,cost,_⟩ := resumed path a.separate none
  refine ⟨a,done,visit,newChild,cost.trans (congrArg (· + 5) a.atCopy.ticks),fun yes => ?_⟩
  obtain ⟨hit,cells,first,second,number⟩ := a.scheduler trace go done yes
  obtain ⟨disjoint,_,data,dst,frame⟩ := a.caller path (if yes then some 2 else none)
  exact ⟨hit,cells,first,second,number,disjoint,data,dst,frame⟩

#print axioms scheduled
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept
