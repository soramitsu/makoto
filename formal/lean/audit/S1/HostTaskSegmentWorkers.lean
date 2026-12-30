import HostTaskSegmentChoice

/-! List the next running tables after exactly one worker selection.
    A live worker can neither fork nor join, so a single choice
    per slot suffices even for an issued mutex callback. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Mutex (Start generic)
open Mutex.Accept
open Mutex.Accept.Continuous.Duration
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Rounds (Log freshPool)
open Coverage.Transcript.Startup.Offset.Alone (Safe)
variable {q v : Start} {r t u : Mutex.Table} {xs ys : Events}
    {tag : Nat} {act : Mutex.Act}
    {m : Mutex.Machine} {o : Heap.Oracle}

open Mutex.Accept.Continuous.Signal (Origins select selected)
open Tasks.Selection (readCell_iff resultAt_iff)
open Rounds (lockAnswer)

open Rounds (Roster NoForkOrJoin)

def choices (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine) (r : Mutex.Table) :=
  (List.range' 2 (r.tasks.next-2)).filterMap fun j => do
    let some (.live tag w) := r.tasks.read j | none
    Continuous.Signal.select p b m r j tag w false

def Worker (m : Mutex.Machine) (r t : Mutex.Table) :=
  ∃ i tag q, i ≠ 1 ∧ r.tasks.read i = some (.live tag q) ∧
    Tasks.Fire m r i tag (m.dispatch q) (.running t)

theorem unchanged (localStep : NoForkOrJoin (m.dispatch q)) :
    Continuous.Signal.select p b m r i tag q true =
      Continuous.Signal.select p b m r i tag q false := by
  unfold Continuous.Signal.select
  generalize m.dispatch q = act at localStep ⊢
  cases act <;> first | rfl | contradiction

theorem listed (origin : Origins p b m) (hit : t ∈ choices p b m r) : Worker m r t := by
  obtain ⟨j,inside,read⟩ := List.mem_filterMap.mp hit
  have span := List.mem_range'_1.mp inside
  split at read <;> try contradiction
  rename_i tag w live
  exact ⟨j,tag,w,by omega,live,Continuous.Signal.selected origin read⟩

theorem exhaustive (origin : Origins p b m) (law : ListenerRules p b m)
    (prior : Tracked p b 2 xs r) : t ∈ choices p b m r ↔ Worker m r t := by
  refine ⟨listed origin,?_⟩
  rintro ⟨j,tag,w,other,live,fire⟩
  obtain ⟨low,high,_,child⟩ := prior.rows.active live
  cases child other
  have paid := prior.issuedAt j (by omega) high
  have steady := unchanged (p := p) (b := b) (r := r) (i := j) (tag := 14)
    (paid.localTurn law live)
  refine List.mem_filterMap.mpr ⟨j,List.mem_range'_1.mpr (by omega),?_⟩
  have alternatives := (exactChoice origin).mp fire
  rw [steady] at alternatives
  simpa only [live] using alternatives.elim id id


#print axioms unchanged
#print axioms listed
#print axioms exhaustive
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
