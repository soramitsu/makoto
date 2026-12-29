import HostTaskEchoCopies

/-! Extend only the spent caller action at the second copy.
    All dispatches already handled by the resumed system are
    unchanged, including worker entry and counter selection. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Mutex (Start generic)
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
variable {p : Schema.Program} {f : Func} {b big : Raw.Budget}
    {q u w : Start} {m : Driver emptyObs} {o : Heap.Oracle}
    {j : Post.Task} {stop final : Post.Config} {ops : List Nat}

open Worker.Joint.Single (cells)

namespace Again
variable {x : Int} {c t : Start} {worker : Raw.Budget} {r : Mutex.Table}


def reoffer (p : Schema.Program) (o : Heap.Oracle) (b worker : Raw.Budget) (q : Start) :
    Mutex.Act :=
  match (system p o b worker).dispatch q with
  | .fault .limit =>
    match refork p o b q with
    | some (u,c) => .spawn 14 c (Mutex.Accept.back u)
    | none => .fault .limit
  | other => other

def extended (p : Schema.Program) (o : Heap.Oracle) (b worker : Raw.Budget) : Mutex.Machine :=
  {system p o b worker with dispatch := reoffer p o b worker}

theorem unchanged (no : refork p o b q = none) :
    (extended p o b worker).dispatch q = (system p o b worker).dispatch q := by
  simp only [extended,reoffer]
  split <;> simp_all only

theorem handled (ordinary : (system p o b worker).dispatch q ≠ .fault .limit) :
    (extended p o b worker).dispatch q = (system p o b worker).dispatch q := by
  simp only [extended,reoffer]

theorem copySpent (copy : sharedCopy q = true) (high : root.budget.steps ≤ q.ctrl.ticks) :
    spent Raw.machine root.budget q.ctrl = true := by
  unfold sharedCopy at copy
  split at copy <;> try contradiction
  rename_i cur tail stack
  cases fetch : Raw.machine.fetch cur with
  | none => simp [fetch] at copy
  | some v =>
    simp [spent,stack,fetch,high]

theorem Offered.waiting (h : Offered p o b q u c) (free : Separate q) :
    (system p o b worker).dispatch q = .fault .limit := by
  obtain ⟨_,copy,either⟩ := previous h.valid free
  have clocks : q.ctrl.ticks = 79 ∨ q.ctrl.ticks = 83 :=
    either.imp (fun f => f.1) (fun f => f.1)
  have done := copySpent copy (by rcases clocks with h | h <;> rw [h] <;> decide)
  have no : handles q = false := by
    have t : q.ctrl.ticks ≠ root.budget.steps ∧ q.ctrl.ticks ≠ 69 := by
      rcases clocks with h | h <;> rw [h] <;> decide
    unfold handles
    cases selection q <;> simp [t.1,t.2]
  have initial : attempt p b q = none := by simp [attempt,no,guard]
  have clear : q.aux 1 = none := by
    rcases either with ⟨_,_,slots⟩|⟨_,_,slots,_⟩ <;> rw [slots] <;> rfl
  rw [retained initial]
  simp [Relay.Entry.Socket.action,clear,done]

theorem dispatchAgain (ok : refork p o b q = some (u,c)) (free : Separate q) :
    (extended p o b worker).dispatch q = .spawn 14 c (Mutex.Accept.back u) := by
  simp [extended,reoffer,(offered ok).waiting free,ok]

theorem extendReplies (base : Contains big root.budget) (service : Contains big worker)
    (parent : Contains big b) :
    OnReplies p big m q ((extended p o b worker).dispatch q) := by
  by_cases spent : (system p o b worker).dispatch q = .fault .limit
  · cases go : refork p o b q with
    | none => rw [unchanged go];exact replies base service parent
    | some pair =>
      obtain ⟨u,c⟩ := pair
      simp only [extended,reoffer,spent,go]
      exact (offered go).fork parent
  rw [handled spent]
  exact replies base service parent

theorem extendFollows (base : Contains big root.budget) (service : Contains big worker)
    (parent : Contains big b) (p : Schema.Program) (inv : Contract emptyObs) (o : Heap.Oracle) :
    Follows p big inv (extended p o b worker) := by
  intro tag q apart frame src first wrapper oracle
  exact extendReplies base service parent

#print axioms unchanged
#print axioms handled
#print axioms copySpent
#print axioms Offered.waiting
#print axioms dispatchAgain
#print axioms extendReplies
#print axioms extendFollows
end Again
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
