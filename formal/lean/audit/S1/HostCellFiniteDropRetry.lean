import HostCellFiniteDropPaths

/-! In the two early poll orders use the completed worker's counter
    for the second load. Reinstall the parent from the new comparison,
    execute the two drops and return within the same 138 ticks. -/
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

open Park.Recheck (limit polledAgain)

theorem retrySteps (ok : Park.Recheck.check bs = some (p,f,s,z,child,g,u,v,q,last)) :
    Moves limit p q last := by
  simp only [Park.Recheck.check,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
  obtain ⟨p,f,s,z,child,g,_,_,_,_,u,_,_,_,v,q,_,_,_,_,result,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := ok
  exact steps result

theorem retried (ok : Park.Recheck.check bs = some (p,f,s,z,child,g,u,v,q,last))
    (ne : name 1 ≠ name 2) :
    (∀ y, Raw.Represents bs y ↔ y = p) ∧ Park.Recheck.Completed p f s z child g u v q last ∧
    ∃ w r, Park.Worker p f s g w r ∧ inspect name r = none ∧
      Tasks.Reachable (full p f) (.running s.firstPool) (.running (Park.finished r)) ∧
      (∀ now cancel timeout, Park.Delivery p limit u w now cancel timeout) ∧
      Tasks.Fire (full p f) (Park.finished r) 1 10
        (.atomic 2 3 (EchoCounter.op .poll (Park.Recheck.save p v))) (.running (polledAgain p r v)) ∧
      (polledAgain p r v).cells = r.cells ∧
      Finished p limit f name (present (polledAgain p r v) q) q last := by
  obtain ⟨unique,done⟩ := Park.Recheck.fromBytes ok
  obtain ⟨w,r,worker,reach,delivery,fire,_,_,_,old,_⟩ := done.cleanup name ne
  have same := (unchanged (v := v) old).trans worker.sameCells
  refine ⟨unique,done,w,r,worker,tooEarly worker.child,reach,delivery,(fire _).mpr rfl,same,?_⟩
  rw [compared old]
  exact finished (reframe old ne done.compared.frame) ne done.exit (retrySteps ok)

#print axioms retrySteps
#print axioms retried

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Joint
