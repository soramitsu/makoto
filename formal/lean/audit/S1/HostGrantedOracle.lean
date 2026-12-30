import HostGrantedLedger

/-! Observe every allocation in the projected history. Shared clones
    reuse an existing allocation. No response after the first two can
    influence a successful check of this form. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open Tasks.Selection.Terminal.Search
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

open Raw.Full.SharedHeap.Schedule

variable {p : Schema.Program} {budget : Raw.Budget} {rest : Mutex.Machine}
    {x y : Tasks.State Mutex.Start Raw.Full.Value Raw.Full.Fault}
    {a r : Denial.Pool} {q : Mutex.Start} {n : Nat} {ids : List Nat}
    {s t : SharedHeap.State} {other : Sweep.Policy Mutex.Start Raw.Full.Value}
    {o : Heap.Oracle}

def Both (o : Heap.Oracle) := o 0 = true ∧ o 1 = true

theorem granted (both : Both o) (early : n < 2) : o n = grant n := by
  rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl
  · exact both.1
  exact both.2

def covered (s : SharedHeap.State) : Sweep.Change → Bool
  | .allocate .. => decide (s.data.next < 2)
  | _ => true

theorem effect (both : Both o) {c : Sweep.Change} (safe : covered s c = true) :
    Sweep.adjust o s c = Sweep.adjust grant s c := by
  cases c with
  | allocate i v =>
    have eq := granted both (of_decide_eq_true safe)
    simp only [Sweep.adjust,SharedHeap.allocate,Heap.run,eq]
  | clone => simp only [Sweep.adjust,SharedHeap.alias,Heap.run]
  | _ => rfl

def paid : SharedHeap.State → List Sweep.Change → Option SharedHeap.State
  | u,[] => some u
  | u,c::cs => do
    guard (covered u c)
    let v ← Sweep.adjust grant u c
    paid v cs

theorem applyPaid (both : Both o) {cs : List Sweep.Change} (ran : paid s cs = some t) :
    Sweep.applyAll o s cs = some t := by
  induction cs generalizing s with
  | nil => exact ran
  | cons c cs ih =>
    simp only [paid,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ran
    obtain ⟨_,safe,v,one,more⟩ := ran
    rw [Sweep.applyAll,effect both safe,one]
    exact ih more

def update (other : Sweep.Policy Mutex.Start Raw.Full.Value)
    (s : SharedHeap.State) (a : Denial.Pool) :
    Tasks.State Mutex.Start Raw.Full.Value Raw.Full.Fault → Option SharedHeap.State
  | .fault _ => none
  | .running z => paid s (other.changes a z)
  | .exit _ => if Sweep.ready other a then Sweep.run s s.roots else none

theorem updated (both : Both o) (ran : update other s a x = some t) :
    Sweep.after other o s a x = some t := by
  cases x with
  | fault | exit => exact ran
  | running => exact applyPaid both ran

#print axioms granted
#print axioms effect
#print axioms applyPaid
#print axioms updated
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant
