import HostGrantedMachine
import HostGrantedReject

/-! Certify all allocation streams with a successful mutex and
    counter, without fixing any later choice. The two finite checks
    are independent. Replay the scheduler with the same service
    driver throughout. -/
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


def status (v : Raw.Full.Value) :=
  v == number 0 .U8 || v == number 2 .U8

def check (p : Schema.Program) (budget : Raw.Budget) (rest : Mutex.Machine)
    (other : Sweep.Policy Mutex.Start Raw.Full.Value) :
    Nat → Tasks.State Mutex.Start Raw.Full.Value Raw.Full.Fault → SharedHeap.State → Bool
  | _,.exit v,t => status v && (other.view.result v).isEmpty && t.cells.isEmpty
  | _,.fault _,_ => false
  | 0,.running r,s => Payload.Inventory.balanced other.view other.read r s.refs
  | n+1,.running r,s =>
    let ids := List.range r.tasks.next
    ids.all (live p budget r) &&
      (turns (machine p budget grant rest) answers r ids).any fun xs =>
        Payload.Inventory.balanced other.view other.read r s.refs &&
          !xs.isEmpty && xs.all fun y => (update other s r y).any (check p budget rest other n y)

theorem replay (both : Both o) (ok : check p budget rest other n x s = true) :
    Sweep.Window.check (machine p budget o rest) answers other o status n x s = true := by
  induction n generalizing x s with
  | zero =>
    cases x with
    | fault => contradiction
    | exit | running => exact ok
  | succ n ih =>
    cases x with
    | fault => contradiction
    | exit => exact ok
    | running r =>
      simp only [check,Bool.and_eq_true,Option.any_eq_true,List.all_eq_true] at ok
      obtain ⟨all,xs,made,⟨held,ne⟩,each⟩ := ok
      rw [Sweep.Window.check,unchanged both (List.all_eq_true.mpr all),made]
      refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨held,ne⟩,?_⟩
      apply List.all_eq_true.mpr
      intro y go
      obtain ⟨t,effect,rest⟩ := each y go
      exact (Option.any_eq_true ..).mpr ⟨t,updated both effect,ih rest⟩

variable {rootId extra : Nat}

theorem protectedAt (both : Both o)
    (ok : check p budget rest policy n (Tasks.initial rootId q) (fresh extra) = true) :
    Sweep.Window.Safe (machine p budget o rest) policy o status n rootId q (fresh extra) :=
  Sweep.Window.sound (exactAnswers _) (valid _) (replay both ok)

def stale (p : Schema.Program) (budget : Raw.Budget) (rest : Mutex.Machine)
    (n : Nat) (q : Mutex.Start) :=
  Sweep.Window.check (machine p budget grant rest) answers Denial.rules grant status n
    (Tasks.initial 10 q) Denial.fresh

theorem impossible
    (ok : check p budget rest policy n (Tasks.initial 10 q) (fresh extra) = true)
    (refused : stale p budget rest n q = false) :
    ¬ Sweep.Window.Safe (machine p budget grant rest) Denial.rules grant status n 10 q Denial.fresh ∧
      ∀ depth, ¬ Sweep.Safe (machine p budget grant rest) Denial.rules grant status depth 10 q Denial.fresh :=
  Sweep.Window.rejected (exactAnswers _) (replay (o := grant) ⟨rfl,rfl⟩ ok) refused

#print axioms replay
#print axioms protectedAt
#print axioms impossible
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant
