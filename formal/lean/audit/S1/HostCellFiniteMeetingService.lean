import HostCellFiniteMeetingWait

/-! The checked Echo worker starts with a closure handoff and a
    fetch-add. Both selections preserve a caller at the park site,
    including when its saved destination is already blocked. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Meeting
open Schema Raw.Full SharedCells HostReserve.VC.Package.Echo.Parent
open Retire (Cleared Resident Released Erased aligned afterCounter afterMutex residual)
open Owners (baseTable)
open Mutex.Lifetime.Retire (Cells erase)
open Ending (Ctrl)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {bs : List UInt8} {p : Schema.Program} {f : Func} {s : Chain} {z child g : Start}
    {a u v q w : Start} {r t : Table} {name : Nat → Nat} {b : Raw.Budget} {last : Ctrl}

open Raw.Full.Goal hiding present
open Joint (present)
open Park (codes)
open Park.Recheck (limit)

variable {now : Nat} {cancel timeout : Int} {m m' : Cooperative.Meta Raw.Full.Value}
    {phase : Phase} {outs : Cooperative.Codes Raw.Full.Value}

open Joined (Path Finishes)
variable {d : Table} {n : Nat}

variable {decl : Func} {body : EchoStart.Body} {mem : Store}

theorem preserve : (present r u).resume 2 14 w = present (r.resume 2 14 w) u := by
  simp only [present,Tasks.Pool.resume,Tasks.Table.put,Tasks.Pool.mk.injEq,
    Tasks.Table.mk.injEq,true_and,and_true]
  funext i
  by_cases eq : i = 1 <;> simp [eq]

theorem enter (live : r.tasks.read 2 = some (.live 14 child))
    (begin : (full p f).dispatch child = .next w) :
    Advances p f u r (r.resume 2 14 w) := by
  have found : (present r u).tasks.read 2 = some (.live 14 child) := live
  refine ⟨⟨_,live⟩,⟨w,rfl⟩,?_,?_⟩
  · rw [Tasks.Selection.select,found]
    simp only [begin,Tasks.Selection.next,preserve]
  · apply Tasks.Step.schedule found
    rw [begin,← preserve]
    exact .next

theorem increment {k : EchoCounter.K Start}
    (live : r.tasks.read 2 = some (.live 14 w)) (count : Again.Count r 0)
    (add : (full p f).dispatch w = .atomic 2 3 (EchoCounter.op .service k)) :
    Advances p f u r (EchoCounter.after r 2 14 2 3 .service k 0) := by
  have found : (present r u).tasks.read 2 = some (.live 14 w) := live
  have zero : (present r u).cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩ := count
  have same : EchoCounter.after (present r u) 2 14 2 3 .service k 0 =
      present (EchoCounter.after r 2 14 2 3 .service k 0) u := by
    rw [EchoCounter.after,preserve]
    rfl
  refine ⟨⟨_,live⟩,⟨k 35 (EchoCounter.word 0),rfl⟩,?_,?_⟩
  · rw [Tasks.Selection.select,found]
    simp only [add,Tasks.Selection.next,Tasks.Selection.readCell_iff.mpr zero]
    rw [← same]
    rfl
  · apply Tasks.Step.schedule found
    rw [add]
    exact (EchoCounter.transition rfl zero).mpr (congrArg Tasks.State.running same.symm)

def loaded (p : Schema.Program) (s : Chain) (z child g : Start) :=
  Detach.result (Detach.granted s z child) p g 0

theorem route (cert : Detach.Checked p f s z child g)
    (h : Serving p z child w decl body mem) :
    let r := loaded p s z child g
    let t := Park.counted p s z child g w body mem
    Tasks.Reachable (full p f) (.running s.firstPool) (.running r) ∧
    Path (Advances p f u) r 2 t ∧ Path (Advances p f u) (r.resume 2 14 w) 1 t := by
  intro r t
  obtain ⟨hit,pending⟩ := waiting cert h.initial
  obtain ⟨first,_,other,count,_⟩ := Detach.pollStep pending.dispatch pending.parent pending.count
  have live : r.tasks.read 2 = some (.live 14 child) := other.trans rfl
  have hand : (full p f).dispatch child = .next w := Detach.handoff h.handoff h.enter
  obtain ⟨_,_,_,_,_,_,_,entry,_⟩ := h.handoff.controls
  have tick : w.ctrl.ticks = 1 := by rw [entry]; rfl
  have add : (full p f).dispatch w =
      .atomic 2 3 (EchoCounter.op .service (WorkerTurn.continuation w body mem)) := by
    have forward : (full p f).dispatch w = work p w := Detach.forward h.handoff
    simp only [forward,work,tick,show (1 == (20 : Nat)) = false by rfl,Bool.false_eq_true,if_false]
    exact h.fired
  have step : Advances p f u (r.resume 2 14 w) t := increment (w := w) rfl count add
  exact ⟨.step hit first,.more (.more .here (enter live hand)) step,.more .here step⟩

#print axioms preserve
#print axioms enter
#print axioms increment
#print axioms route

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Meeting
