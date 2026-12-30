import TaskSelectionScheduled
import HostTaskAgreement

/-! Search using the worker's actual code at the decoded spawn index.
    The worker need not be a constant function. The two tests are
    separate so that the fallback cannot mask a bad worker result. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Fork.Budgeted
open Schema Raw.Full HostLive HostBox
open Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {obs : Obs} {bytes : List UInt8} {b : Raw.Budget}
    {fuel i n : Nat} {plan : TaskProgram.Plan}

variable {fallback : Nat} {test : Nat → Bool}
variable {α β γ : Type} [DecidableEq β] {m : Tasks.Machine α β γ}
    {post : β → Prop} {s : Tasks.State α β γ} {k : Nat}

theorem extend (ok : Tasks.Bound.finishes m post n s) (le : n ≤ k) :
    Tasks.Bound.finishes m post k s := by
  induction n generalizing k s with
  | zero =>
    cases s with
    | exit => simpa only [Tasks.Bound.finishes] using ok
    | fault | running => contradiction
  | succ n ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      cases s with
      | exit => exact ok
      | fault => contradiction
      | running => exact ⟨ok.1,fun y h => ih (ok.2 y h) (Nat.le_of_succ_le_succ le)⟩

#print axioms extend

def policy (fallback : Nat) (test : Nat → Bool) : Payload obs → Bool
  | .offer .. => false
  | .value x => x == fallback || test x

def directRun (p : Schema.Program) (obs : Obs) (a : Input) (fallback : Nat)
    (test : Nat → Bool) (k : Nat) :=
  let d := driver a fallback obs
  judge (machine p d) (Explore.answers p d) (policy fallback test) k (boot obs)

def minimum (bytes : List UInt8) (obs : Obs) (b : Raw.Budget) (fuel : Nat)
    (test : Nat → Bool) (k : Nat) := do
  let p ← GateRaw.Release.decode bytes
  let (i,fallback) ← TaskProgram.launch p
  guard (check p obs b fuel test)
  let n+1 := k | none
  let a := request i b fuel
  guard ((← directRun p obs a fallback test (n+1)) && !(← directRun p obs a fallback test n))
  return (p,i,fallback)

theorem policySpec (x : Payload obs) :
    policy fallback test x = true ↔
      (invariant fallback (fun z => test z = true) obs).result 0 x := by
  cases x <;> simp [policy,invariant]

variable [DecidableEq (Payload obs)] {a : Input}

theorem verdict {flag : Bool} (h : directRun p obs a fallback test n = some flag) :
    flag = true ↔ Tasks.Bound.finishes (machine p (driver a fallback obs))
      ((invariant fallback (fun z => test z = true) obs).result 0) n (boot obs) := by
  have eq : (fun v : Payload obs => policy fallback test v = true) =
      (invariant fallback (fun z => test z = true) obs).result 0 :=
    funext fun v => propext (policySpec v)
  rw [← eq]
  exact Explore.judged 0 h

theorem exact (yes : directRun p obs a fallback test (n+1) = some true)
    (no : directRun p obs a fallback test n = some false) (k : Nat) :
    Tasks.Bound.finishes (machine p (driver a fallback obs))
      ((invariant fallback (fun z => test z = true) obs).result 0) k (boot obs) ↔ n+1 ≤ k := by
  constructor
  · intro done
    apply Nat.lt_of_not_ge
    intro short
    have bad := (verdict no).mpr (extend done short)
    contradiction
  · exact fun le => extend ((verdict yes).mp rfl) le

#print axioms policySpec
#print axioms verdict
#print axioms exact
end Makoto.S1.HostReserve.VC.Scheduled.Fork.Budgeted
