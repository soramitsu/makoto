import HostGrantedFamilyReady
import HostGrantedFamilyEdges

/-! No bound on the number of steps, interleavings or total cost.
    The final slot watermark supplies room for every earlier birth.
    A single shared table follows the complete history. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}

inductive Path (m : Mutex.Machine) (r : Mutex.Table) : Mutex.Table → Prop where
  | start : Frames r → Path m r r
  | step {t u : Mutex.Table} : Path m r t → Tasks.Step m (.running t) (.running u) →
      Frames u → Path m r u

inductive Lift (m : Mutex.Machine) (o : Heap.Oracle) (r : Mutex.Table) (s : SharedHeap.State) :
    Mutex.Table → SharedHeap.State → Prop where
  | start : Lift m o r s r s
  | step {t u : Mutex.Table} {x y : SharedHeap.State} :
      Lift m o r s t x → Tasks.Step m (.running t) (.running u) →
      Sweep.applyAll o x (policy.changes t u) = some y → Lift m o r s u y

theorem Path.last (path : Path m r t) : Frames t := by
  cases path <;> assumption

theorem project {s x : SharedHeap.State} (path : Lift m o r s t x) :
    Tasks.Reachable m (.running r) (.running t) := by
  induction path with
  | start => exact .refl
  | step _ go _ ih => exact .step ih go

theorem tracked {s x start : SharedHeap.State} (path : Lift m o r s t x)
    (before : Sweep.Track m policy o 10 q start (.running r) s) :
    Sweep.Track m policy o 10 q start (.running t) x := by
  induction path with
  | start => exact before
  | step _ go change ih => exact .next ih go change

theorem paid {s x : SharedHeap.State} (path : Lift m o r s t x) (good : SharedHeap.Good s) :
    SharedHeap.Kept s x := by
  induction path with
  | start => exact ⟨good,.refl _⟩
  | step _ _ change ih => exact ih.trans (Sweep.kept ih.1 change)

theorem lift (path : Path m r t) (initial : r.tasks.next = 2) (room : t.tasks.next ≤ extra+2) :
    Lift m o r (ledger extra []) t (ledger extra (workers t)) := by
  induction path with
  | start h => rw [empty h initial];exact .start
  | step prior go h ih =>
    have before := prior.last
    exact .step (ih (Nat.le_trans (advances before go) room)) go (transition before h go room)

theorem account (path : Path m r t) (initial : r.tasks.next = 2)
    (room : t.tasks.next ≤ extra+2) (o : Heap.Oracle) :
    Lift m o r (ledger extra []) t (ledger extra (workers t)) ∧
    SharedHeap.Kept (ledger extra []) (ledger extra (workers t)) ∧
    Payload.Holds policy.view policy.read (ledger extra (workers t)) t ∧
      (ledger extra (workers t)).data = (ledger extra []).data := by
  have run := lift (o := o) path initial room
  have ok := paid run (base _)
  exact ⟨run,ok,aligned path.last ok.1,rfl⟩

theorem sufficient (path : Path m r t) (initial : r.tasks.next = 2) (o : Heap.Oracle) :
    ∃ s, Lift m o r (ledger (t.tasks.next-2) []) t s ∧
      SharedHeap.Kept (ledger (t.tasks.next-2) []) s ∧ Payload.Holds policy.view policy.read s t ∧
      s.data = (ledger (t.tasks.next-2) []).data :=
  ⟨_,account path initial (by omega) o⟩

#print axioms Path.last
#print axioms project
#print axioms tracked
#print axioms paid
#print axioms lift
#print axioms account
#print axioms sufficient
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
