import HostCellFiniteDropResult

/-! A poll of one can happen either just before worker return or
    just after it. In the first order the intermediate pool must
    refuse reclamation. Both orders run the same source cleanup. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Joint
open Schema Raw.Full Raw.Full.Goal SharedCells HostReserve.VC.Package.Echo.Parent
open Retire (Cleared Resident Released Erased aligned afterCounter afterMutex residual)
open Owners (baseTable)
open Mutex.Lifetime.Retire (Cells erase)
open Ending (Ctrl)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {bs : List UInt8} {p : Schema.Program} {f : Func} {s : Chain} {z child g : Start}
    {a u v q w : Start} {r t : Table} {name : Nat → Nat} {b : Raw.Budget} {last : Ctrl}

open Mutex.Lifetime (owners)
open SharedHeap.Schedule (Aligned)
open Ending (here stepAt nextAt)

theorem tooEarly (active : r.tasks.read 2 = some (.live 14 w)) : inspect name r = none := by
  simp only [inspect,active,guard]
  split <;> simp
  split <;> rfl

theorem directSteps (ok : Ending.check bs = some (p,f,s,z,child,g,u,last)) :
    Moves Ending.enough p u last := by
  simp only [Ending.check,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
  obtain ⟨p,f,s,z,child,g,_,_,_,_,u,_,_,_,_,result,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := ok
  exact steps result

theorem direct (ok : Ending.check bs = some (p,f,s,z,child,g,u,last))
    (ne : name 1 ≠ name 2) :
    (∀ y, Raw.Represents bs y ↔ y = p) ∧ Ending.Completed p f s z child g u last ∧
    (∃ r w, Waiting p f z g r 2 ∧
      let t := polled p g r 2
      Late.Notification p f g t w ∧ inspect name t = none ∧
      Tasks.Reachable (full p f) (.running s.firstPool) (.running (Park.finished t)) ∧
      Finished p Ending.enough f name (present (Park.finished t) u) u last) ∧
    ∃ r, Waiting p f z g r 3 ∧
      let t := polled p g r 3
      Tasks.Reachable (full p f) (.running s.firstPool) (.running t) ∧
      Finished p Ending.enough f name (present t u) u last := by
  obtain ⟨unique,done⟩ := Ending.fromBytes ok
  have took := directSteps ok
  obtain ⟨r,w,_,wait,notify,path,_,ready⟩ := done.afterAdd name ne
  obtain ⟨t,_,later,run,clear,_⟩ := done.cleanup name ne
  exact ⟨unique,done,⟨r,w,wait,notify,tooEarly notify.child,path,
      finished (reframe ready ne done.active) ne done.exit took⟩,
    t,later,run,finished (reframe clear ne done.active) ne done.exit took⟩

#print axioms tooEarly
#print axioms directSteps
#print axioms direct

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Joint
