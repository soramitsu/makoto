import HostCellFiniteRetryBytes

/-! Reinstall the parent at its current instruction. Its scalar store
    may have changed. Ownership is reconstructed by inspecting the new
    task table, including the completed worker and all other entries. -/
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

def present (r : Table) (q : Start) : Table := r.resume 1 10 q

theorem reframe (old : Cleared p name r u) (ne : name 1 ≠ name 2)
    (slots : q.aux = fixed) : Cleared p name (present r q) q := by
  have live : (present r q).tasks.read 1 = some (.live 10 q) := rfl
  have done : (present r q).tasks.read 2 = some (.done 14 Raw.Full.unit) := old.worker
  have rest (i : Nat) (one : i ≠ 1) (two : i ≠ 2) : (present r q).tasks.read i = none := by
    simp only [present,Tasks.Pool.resume,Tasks.Table.put,one,ite_false,old.rest i one two]
  have blank := rest 0 (by decide) (by decide)
  have reg : Resident p (present r q) :=
    ⟨old.resident.typed,old.resident.mutex,old.resident.cells,old.resident.tasks⟩
  have count : Again.Count (present r q) 1 := old.counter
  have own := aligned ne reg.tasks blank live done slots
  have erased : Erased name (present r q) := Retire.erasedBoth ne reg count
  refine ⟨reg,count,live,done,rest,slots,own,old.released,erased,?_⟩
  have valid : Retire.parentSlots fixed = true := by decide
  unfold Again.Count at count
  simp [Retire.project,ne,reg.tasks,reg.cells,blank,live,done,slots,valid,reg.mutex,count,
    old.released.counter,erased.counter,old.released.mutex,erased.mutex,guard]

theorem idempotent {i : Nat} {A : Type} {h : Tasks.Table A} {x : A}
    (equal : h.read i = some x) : h.put i (some x) = h := by
  obtain ⟨n,read⟩ := h
  simp only [Tasks.Table.put,Tasks.Table.mk.injEq,true_and]
  funext j
  by_cases eq : j = i
  · subst j
    exact (if_pos rfl).trans equal.symm
  · exact if_neg eq

open Park.Recheck (polledAgain loaded)

theorem unchanged (old : Cleared p name (Park.finished r) u) :
    (polledAgain p r v).cells = (Park.finished r).cells := by
  exact idempotent old.counter

theorem compared (old : Cleared p name (Park.finished r) u) :
    present (polledAgain p r v) q = present (Park.finished r) q := by
  have same := unchanged (v := v) old
  apply Tasks.Pool.mk.injEq .. |>.mpr
  refine ⟨?_,same⟩
  simp only [polledAgain,EchoCounter.after,Tasks.Pool.resume,
    Tasks.Pool.replaceCell,Tasks.Table.put,Tasks.Table.mk.injEq,true_and]
  funext i
  by_cases eq : i = 1 <;> simp [eq]

#print axioms reframe
#print axioms unchanged
#print axioms compared

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Joint
