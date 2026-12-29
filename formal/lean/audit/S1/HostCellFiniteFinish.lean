import HostCellFiniteThreshold
import HostCellFiniteLate

/-! Connect the post-increment poll and ownership projection to
    the two drops and the zero return. The task table gives the
    prefix to the poll. The full raw control replay uses one budget. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Ending
open Schema Raw.Full Raw.Full.Goal SharedCells HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def check (bs : List UInt8) :
    Option (Schema.Program × Func × Chain × Start × Start × Start × Start × Ctrl) := do
  let (p,f,s,z,child,g) ← Detach.check bs
  guard (EchoHandoff.verify p && EchoClose.accepts p && (WorkerTurn.first z).status == -1)
  let (a,u) ← Detach.cut p f g 1
  guard ((Detach.tailSites a).isEmpty && returned p u)
  let last ← release p f u
  return (p,f,s,z,child,g,u,last)

variable {bs : List UInt8} {p : Schema.Program} {f : Func} {s : Chain}
    {z child g u : Start} {last : Ctrl}

structure Completed (p : Schema.Program) (f : Func) (s : Chain) (z child g u : Start)
    (last : Ctrl) : Prop where
  parent : Detach.Checked p f s z child g
  poll : ∃ a, Detach.Cutoff p f g 1 a u
  frame : u.aux = (Detach.resume p g 1).aux
  active : u.aux = fixed
  free : Separate u
  exit : Ended p f u last
  played : ∃ c xs, Execution p c xs last
  afterAdd : ∀ name : Nat → Nat, name 1 ≠ name 2 →
    ∃ r q, Tasks.Reachable (full p f) (.running s.firstPool) (.running r) ∧
      Waiting p f z g r 2 ∧
      let v := polled p g r 2
      Late.Notification p f g v q ∧
      Tasks.Reachable (full p f) (.running s.firstPool) (.running (Park.finished v)) ∧
      (Detach.resume p g 1).aux = fixed ∧
      Retire.Cleared p name (Park.finished v) (Detach.resume p g 1)
  cleanup : ∀ name : Nat → Nat, name 1 ≠ name 2 →
    ∃ r, Tasks.Reachable (full p f) (.running s.firstPool) (.running r) ∧
      Waiting p f z g r 3 ∧
      let v := polled p g r 3
      Tasks.Reachable (full p f) (.running s.firstPool) (.running v) ∧
      Retire.Cleared p name v (Detach.resume p g 1) ∧
      ∀ i, (Retire.residual v).read i = none

theorem fromBytes (ok : check bs = some (p,f,s,z,child,g,u,last)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ Completed p f s z child g u last := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
  obtain ⟨p,f,s,z,child,g,read,_,guarded,a,u,path,_,tail,_,result,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := ok
  have job : serviceCheck bs = some (p,s,z,child) := by
    simp only [Detach.check,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.exists,Prod.mk.injEq] at read
    obtain ⟨p,s,z,child,start,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
      rfl,rfl,rfl,rfl,rfl,rfl⟩ := read
    simp only [serviceCheck,start,Option.bind_eq_bind,Option.bind_some,guarded,guard,if_true,pure]
  obtain ⟨unique,cert⟩ := Detach.fromBytes read
  obtain ⟨_,_,_,_,pending,_⟩ := cert.steps
  have atTest := Detach.cutoff pending path
  obtain ⟨_,_,prior,_⟩ := (atTest.first grant).result
  obtain ⟨_,free,after,_⟩ := (atTest.pop grant).result
  obtain ⟨direct,value⟩ := Bool.and_eq_true_iff.mp tail
  have done := ended result value
  refine ⟨unique,cert,⟨a,atTest⟩,after.trans prior,(after.trans prior).trans pending.frame,
    free,done,execution cert atTest (List.isEmpty_iff.mp direct) done,
    fun _ ne => (Late.fromBytes read job ne).2,?_⟩
  intro name ne
  obtain ⟨_,r,reach,wait,_,poll,_,clear⟩ := Retire.fromBytes read job ne
  exact ⟨r,reach,wait,poll,clear,clear.erased.empty⟩

#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Ending
