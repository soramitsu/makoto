import HostTaskVariableContinue

/-! Apply the combined driver to the actual caller family, preserving
    all input duties and the bound on consecutive worker turns.
    No fairness assumption or fixed waiter id enters that bound. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC (actual)
variable {o : Heap.Oracle} {req : HostBox.Request obs} {q : Node obs}
    {f : Schema.Func} {c : Raw.Config Raw.Window} {t : Store}
variable {m : Driver obs} {r u : Pool obs} {v : Node obs} {z : PoolState obs}

open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept.Continuous.Duration
open Listener.Configured (finishAt)
variable {pick : Profiles.Policy} {minimum extra : Nat} {worker : Raw.Budget}
    {a : HostReserve.VC.Input} {prior : Drivers} {m₀ : Mutex.Machine}

theorem constructors (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine) :
    Constructor.machine p b o (enable p worker m) =
      enable p worker (Constructor.machine p b o m) := by
  apply congrArg (fun dispatch => Tasks.Machine.mk dispatch m.wrap)
  funext w
  simp only [Constructor.machine,Constructor.driver,Constructor.fallback,enable]
  cases Constructor.make p b w with
  | some => rfl
  | none => cases Constructor.wrapper p b w <;> rfl

noncomputable def continued (pick : Profiles.Policy) (p : Schema.Program)
    (minimum extra : Nat) (worker : Raw.Budget) (prior : Drivers) : Drivers := by
  classical
  let base := configured pick p minimum extra worker prior
  exact fun obs a =>
    if h : obs = emptyObs then
      if Profiles.caller a then
        h.symm ▸ enable p worker
          (finishAt p a.budget.depth minimum (extra+1) (base emptyObs a))
      else prior obs a
    else prior obs a

theorem issued (caller : Profiles.caller a) :
    continued pick p minimum extra worker prior emptyObs a =
      enable p worker (finishAt p a.budget.depth minimum (extra+1)
        (configured pick p minimum extra worker prior emptyObs a)) := by
  simp [continued,caller]

theorem rules (code : Mutex.Accept.Continuous.Duration.layout p = true)
    (entry : clearEntry p = true) (caller : Profiles.caller a)
    (i : Nat) (rs : Machine.Tape emptyObs) :
    let α := Profiles.atStep a i
    ListenerRules p worker (Constructor.machine p (actual α o rs).budget o
      (continued pick p minimum extra worker prior emptyObs α)) := by
  intro α
  have h : Profiles.caller α := caller
  rw [issued h,constructors]
  apply ListenerRules.enableWorker
  apply Listener.Configured.extended
  exact profileRules code entry caller i rs

theorem allCases (ok : echo bs = some p) (ready : check p = true)
    (minimum extra cap steps : Nat) (pick : Profiles.Policy)
    (worker : Raw.Budget) (prior : Drivers) :
    let base := continued pick p minimum extra worker prior
    Certified bs p (relative base) ↔ CheckAll p base cap steps :=
  allBytes ok ready _ _ _


#print axioms constructors
#print axioms issued
#print axioms rules
#print axioms allCases
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
