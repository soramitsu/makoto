import HostCellFiniteAccept
import HostCellFiniteProgram
import HostCellScheduled

/-! Decode the four captures at the reached launch. The fourth argument
    carries the scheduler's task identifier through both calls. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
open Schema Raw.Full Raw.Full.Goal SharedCells HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f decl : Func} {q h a z child : Start}
    {out : Goal.Out} {s : Chain}

def capture (p : Schema.Program) (q : Start) :
    Option (HostSpawn.Request) := do
  let f ← p.fns[10]?
  guard ([31,32,33,34,35].all (hole q))
  let src ← parentSlots q
  let (n,one) ← EchoShared.putCopy grant q.data.next 12 31 32 src.slots
  let (m,two) ← EchoShared.putCopy grant n 17 33 34 one
  guard (m = q.data.next)
  HostSpawn.Decoded.request f {src with slots := two} 35 14 EchoParent.captures

def request := EchoSpawn.request (cells.parent 1 1) (cells.args 1 1)


def worker (p : Schema.Program) (source : Start) (a : HostSpawn.Request) :
    Option Start := do
  let some (.scalar (.num .i64 x)) := a.entry 0 | none
  let some (.scalar (.num .u64 y)) := a.entry 3 | none
  let some (.shared (.mutex m)) := a.entry 1 | none
  let some (.shared (.atomic n)) := a.entry 2 | none
  let [mu,atom] := a.copies | none
  guard ((a.residual a.dst).isNone && clearAfterArgs a.entry && a.tag == 14 && a.dst == 35 &&
    m == cells.mutexId && n == cells.counterId && HostSpawn.same mu cells.mu &&
    HostSpawn.same atom cells.atom)
  Child.spawn p budget source cells x y


theorem Accepted.links [Goal.Meaning] (t : Accepted p f q h a z)
    (check : EchoParent.Launch.inspect p = some (decl,out)) :
    EchoParent.Fork p cells 1 1 (store a) ∧
    EchoParent.Launch.Delivered p decl out cells 1 1 ∧
    capture p a = some request ∧ worker p z request = Child.spawn p budget z cells 1 1 := by
  have shared : EchoShared.check p = true := by
    simp only [EchoParent.Launch.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Static.guarded,Bool.and_eq_true] at check
    exact check.choose_spec.1.1
  have fork : EchoParent.Fork p cells 1 1 (store a) :=
    ⟨t.socket,t.poll.parent,by decide,by decide,by decide,
      EchoParent.parentReady shared cells (by decide) (by decide)⟩
  have delivered := EchoParent.Launch.delivers check fork
  have slots : parentSlots a = some (cells.parent 1 1) := by
    simp only [parentSlots,t.socket,t.poll.parent]
    change some (attach a 1 1) = _
    simp only [attach,t.frame]
    rfl
  obtain ⟨u,one,two,_⟩ := fork.clonedArgs grant a.data.next
  have copied : HostSpawn.Decoded.request decl
      {cells.parent 1 1 with slots := (cells.cloned 1 1).slots}
      35 14 EchoParent.captures = some request := fork.dispatch delivered.source
  have free := List.all_eq_true.mpr t.holes
  refine ⟨fork,delivered,?_,rfl⟩
  simp [capture,delivered.source,free,slots,one,two,copied,guard]

def launch (p : Schema.Program) (start : Start) : Option (Start × Start) := do
  let f ← p.fns[10]?
  let q ← runPathAt budget p f [25,26] start
  let (_,a,z) ← acceptOne p f q
  let r ← capture p a
  return (z,← worker p z r)

theorem launched [Goal.Meaning] (init : begin p = some (f,s,q))
    (read : acceptOne p f q = some (h,a,z))
    (check : EchoParent.Launch.inspect p = some (decl,out))
    (born : Child.spawn p budget z cells 1 1 = some child) :
    launch p (s.success grant) = some (z,child) := by
  have ready := (program init).2.2.2
  obtain ⟨_,_,got,spawn⟩ := (accepted ready read).links check
  simp only [begin,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at init
  obtain ⟨_,_,_,entry,_,_,_,_,_,next,_,_,rfl,rfl,rfl⟩ := init
  simp [launch,entry,next,read,got,spawn,born]

#print axioms Accepted.links
#print axioms launched
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
