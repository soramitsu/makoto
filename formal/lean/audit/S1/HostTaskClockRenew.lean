import HostTaskClockAllocation
import HostTaskClockSpawn

/-! Select an explicit service allowance at each dispatch. Both
    ceilings are absolute. Neither changes the live state, the worker
    allowance nor the choice of arithmetic. A limit is still a fault.
    The entry driver can run a constructor only when its action agrees
    with the dispatch at the service allowance. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
variable {q : Mutex.Start} {d : Request} {x : Wrap} {rest : Mutex.Machine}

open Transcript.Startup.Guard (Operations operations)
variable {a : HostBox.Request emptyObs} {worker : Raw.Budget} {minimum slice : Nat}

def allowedUntil (minimum slice : Nat) (q : Mutex.Start) := max minimum (q.ctrl.ticks + slice)

def renew (p : Schema.Program) (a : HostBox.Request emptyObs)
    (minimum slice : Nat) (worker : Raw.Budget) : Mutex.Machine where
  dispatch q := (checkedMachine p (recap a (allowedUntil minimum slice q)) worker).dispatch q
  wrap := (checkedMachine p a worker).wrap

theorem included (q : Mutex.Start) (minimum slice : Nat) :
    minimum ≤ allowedUntil minimum slice q ∧ q.ctrl.ticks + slice ≤ allowedUntil minimum slice q :=
  ⟨Nat.le_max_left _ _,Nat.le_max_right _ _⟩

theorem renewAction (le : n ≤ minimum) (q : Mutex.Start) :
    (machine p (recap a n).budget a.oracle (renew p a minimum slice worker)).dispatch q =
      (renew p a minimum slice worker).dispatch q := by
  let j := allowedUntil minimum slice q
  let supplied := checkedMachine p (recap a j) worker
  have agree : (renew p a minimum slice worker).dispatch q = supplied.dispatch q := rfl
  have lifted : (machine p (recap a n).budget a.oracle (renew p a minimum slice worker)).dispatch q =
      (machine p (recap a n).budget a.oracle supplied).dispatch q := by
    simp only [machine,driver,Constructor.fallback,agree]
  have paid : n ≤ j := Nat.le_trans le (included _ _ _).1
  exact lifted.trans (nestedAction (b := (recap a n).budget)
    (large := (recap a j).budget) paid rfl p a.oracle (checkedTail p (recap a j) worker) q)

theorem renewAt (le : n ≤ minimum) (p : Schema.Program) (a : HostBox.Request emptyObs)
    (slice : Nat) (worker : Raw.Budget) :
    machine p (recap a n).budget a.oracle (renew p a minimum slice worker) =
      renew p a minimum slice worker := by
  have same := funext (renewAction (p := p) (a := a) (slice := slice) (worker := worker) le)
  exact congrArg (fun fn => (⟨fn,(renew p a minimum slice worker).wrap⟩ : Mutex.Machine)) same

theorem renewRules (p : Schema.Program) (a : HostBox.Request emptyObs)
    (minimum slice : Nat) (worker : Raw.Budget) : Operations p worker (renew p a minimum slice worker) := by
  have each (q : Mutex.Start) := operations p (recap a (allowedUntil minimum slice q)) worker a.oracle
  exact ⟨fun q => (each q).cells q,fun q => (each q).birth q,fun q => (each q).hold q,
    (operations p a worker a.oracle).wrap,fun q => (each q).slots q⟩


#print axioms included
#print axioms renewAction
#print axioms renewAt
#print axioms renewRules
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
