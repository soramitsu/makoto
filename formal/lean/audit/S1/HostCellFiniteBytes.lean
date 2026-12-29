import HostCellFiniteSchedule

/-! From a single decode through both allocation grants, the parent's
    nonzero wake identifier and each outcome of the first fork. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
open Schema Raw.Full Raw.Full.Goal SharedCells HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def check (bs : List UInt8) :
    Option (Schema.Program × Chain × Start × Start) := do
  let p ← EchoLock.decode bs
  let (f,s,q) ← begin p
  guard (pending p (s.success grant) && EchoStart.verify p)
  let _ ← EchoParent.Launch.inspect p
  let (_,_,z) ← acceptOne p f q
  let child ← Child.spawn p budget z cells 1 1
  return (p,s,z,child)

variable {bs : List UInt8} {p : Schema.Program} {s : Chain} {z child : Start}

structure Spawned (p : Schema.Program) (s : Chain) (z child : Start) : Prop where
  setup : Setup p s
  actual : ∃ f q h a, First p f s.first.before ∧
    (∀ o, RouteAt budget p f o [25,26] (s.success grant) q) ∧
    Accepted p f q h a z ∧ capture p a = some request
  launch : (host p).dispatch (s.success grant) = .spawn 14 child (back z)
  exactChoice : ∀ u, Choices.Chosen (host p) (s.finished grant) 1 u ↔
    ∃ yes, u = .running (resultPool (s.finished grant) z child yes)
  answers : ∀ yes, Answer p s z child yes
  service : let r := resultPool (s.finished grant) z child true
    ∃ g body sp w, EchoStart.Worker p g body sp ∧
      Child.Dispatch p g body z budget cells 1 1 child w ∧
      Child.enter p budget child = some w ∧
      Tasks.Reachable (host p) (.running s.firstPool) (.running (r.resume 2 14 w)) ∧
      (r.resume 2 14 w).cells = (s.finished grant).cells ∧
      (r.resume 2 14 w).tasks.read 1 = some (.live 10 (back z (some 2))) ∧
      (r.resume 2 14 w).tasks.read 2 = some (.live 14 w)

theorem spawnedFromBytes (ok : check bs = some (p,s,z,child)) :
    (∀ v, Raw.Represents bs v ↔ v = p) ∧ Spawned p s z child := by
  letI : Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  simp only [check,EchoLock.decodeExact,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists,Calls.guarded,
    Bool.and_eq_true] at ok
  obtain ⟨p,unique,f,s,q,init,_,⟨due,checked⟩,decl,out,link,h,a,z,read,child,born,
    rfl,rfl,rfl,rfl⟩ := ok
  obtain ⟨start,t,paths,cur⟩ := program init
  have arrive := accepted cur read
  obtain ⟨_,delivered,cap,_⟩ := arrive.links link
  have go := t.issued due (launched init read link born)
  have answers := replies t arrive go
  refine ⟨Raw.uniqueAt unique,t,⟨f,q,h,a,start,paths,arrive,cap⟩,go,alternatives t go,answers,?_⟩
  intro r
  obtain ⟨g,body,sp,point⟩ := EchoStart.verified checked
  obtain ⟨u,w,made,entered,d⟩ := Child.handoff delivered point z budget (by decide) (by decide)
  cases Option.some.inj (made.symm.trans born)
  obtain ⟨hit,parent,live,_,same,_⟩ := answers true
  refine ⟨g,body,sp,w,point,d,entered,.step hit ?_,same,parent,rfl⟩
  have worker : r.tasks.read 2 = some (.live 14 child) := live
  refine .schedule worker ?_
  rw [transfer d entered]
  exact .next

#print axioms spawnedFromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
