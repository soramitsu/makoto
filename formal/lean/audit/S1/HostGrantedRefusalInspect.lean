import HostGrantedRefusalAnswers

/-! Check all successors through the refusal exit. Match every
    live wrapper and require cleanup to release all cells. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family.Refusal
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open Tasks.Selection.Terminal.Search
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {rest : Mutex.Machine}
    {u v : Tasks.State Mutex.Start Raw.Full.Value Raw.Full.Fault}
    {a r : Denial.Pool} {q : Mutex.Start} {n : Nat} {ids : List Nat}
    {s t : SharedHeap.State} {o z : Heap.Oracle} {cs : List Sweep.Change}

def update (z : Heap.Oracle) (s : SharedHeap.State) (r : Mutex.Table) :
    Tasks.State Mutex.Start Raw.Full.Value Raw.Full.Fault → Option SharedHeap.State
  | .running a => allocate z s (policy.changes r a)
  | u => Sweep.after policy z s r u

theorem effects (bits : Same o z) (step : update z s r u = some t) :
    Sweep.after policy o s r u = some t := by
  cases u with
  | running => exact allocated bits step
  | fault | exit => exact step

def inspect (p : Schema.Program) (b : Raw.Budget) (rest : Mutex.Machine) (z : Heap.Oracle) :
    Nat → Tasks.State Mutex.Start Raw.Full.Value Raw.Full.Fault → SharedHeap.State → Bool
  | k,.exit v,t => decide (k = 0 ∧ v = number 2 .U8) &&
      (Denial.status v && (policy.view.result v).isEmpty && t.cells.isEmpty)
  | _,.fault _,_ => false
  | 0,.running _,_ => false
  | n+1,.running r,s =>
    let ids := List.range r.tasks.next
    decide (r.tasks.next = 2) && ids.all (live p b r) &&
      (turns (machine p b z rest) answers r ids).any fun xs =>
        Payload.Inventory.balanced policy.view policy.read r s.refs &&
          !xs.isEmpty && xs.all fun y => (update z s r y).any (inspect p b rest z n y)

theorem checked (bits : Same o z) (ok : inspect p b rest z n u s = true) :
    Sweep.check (machine p b o rest) answers policy o Denial.status n u s = true := by
  induction n generalizing u s with
  | zero => cases u <;> first | exact ok | exact (Bool.and_eq_true_iff.mp ok).2
  | succ n ih =>
    cases u with
    | fault => exact ok
    | exit => exact (Bool.and_eq_true_iff.mp ok).2
    | running r =>
      simp only [inspect,Bool.and_eq_true,Option.any_eq_true,List.all_eq_true] at ok
      obtain ⟨⟨_,all⟩,xs,made,⟨held,ne⟩,each⟩ := ok
      rw [Sweep.check,turnsAt bits (List.all_eq_true.mpr all),made]
      refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨held,ne⟩,?_⟩
      apply List.all_eq_true.mpr
      intro y go
      obtain ⟨t,effect,more⟩ := each y go
      exact (Option.any_eq_true ..).mpr ⟨t,effects bits effect,ih more⟩

#print axioms effects
#print axioms checked
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family.Refusal
