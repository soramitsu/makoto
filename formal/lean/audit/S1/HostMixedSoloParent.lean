import HostTaskSegmentProof

/-! At a handoff, use a bounded worker interval in place of an
    unbounded safety premise. Keep every oracle, input and tape.
    Other observation functions still use their prior drivers. -/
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
open Listener.Segments (ByParent)
variable {pick : Profiles.Policy} {minimum extra : Nat} {worker : Raw.Budget}
    {a : HostReserve.VC.Input} {prior : Drivers}

def checkResult (p : Schema.Program) (req : HostBox.Request emptyObs)
    (base : Mutex.Machine) (worker : Raw.Budget) : Dispatch.Result emptyObs → Prop
  | .ordinary (.success _) => True
  | .ordinary (.rejected why ..) => why = .limit
  | .handoff q =>
    ByParent (Constructor.machine p req.budget req.oracle base) worker (Rounds.freshPool q)

theorem atInput (code : Mutex.Accept.Continuous.Duration.layout p = true)
    (entry : clearEntry p = true) (caller : Profiles.caller a)
    (tape : Machine.Tape emptyObs) (out : Dispatch.Result emptyObs) :
    let req := actual a o tape
    let base := continued pick p minimum extra worker prior emptyObs a
    Runtime p req base out ↔ checkResult p req base worker out := by
  cases out with
  | ordinary x => cases x <;> exact Iff.rfl
  | handoff q =>
    have law := rules (pick := pick) (minimum := minimum) (extra := extra) (worker := worker)
      (prior := prior) (o := o) code entry caller a.budget.steps tape
    have id : (actual a o tape).fid = 10 := caller.1
    simp only [Runtime,checkResult,id]
    exact Listener.Segments.initial law q

def MainCases (bs : List UInt8) (p : Schema.Program) (base : Drivers) (worker : Raw.Budget) :=
  ∀ a, Awake a → a.next = 0 → ∀ (rs : Machine.Tape emptyObs) o,
    let req := actual a o rs
    checkResult p req (base emptyObs a) worker (Dispatch.read bs req)

def OtherCases (bs : List UInt8) (p : Schema.Program) (prior : Drivers) :=
  ∀ a, Awake a → a.next = 0 → ∀ obs, obs ≠ emptyObs → ∀ (rs : Machine.Tape obs) o,
    let req := actual a o rs
    Runtime p req (prior obs a) (Dispatch.read bs req)

theorem splitInputs (ok : echo bs = some p) (ready : check p = true)
    (code : Mutex.Accept.Continuous.Duration.layout p = true) (entry : clearEntry p = true)
    (minimum extra : Nat) (pick : Profiles.Policy) (worker : Raw.Budget) (prior : Drivers) :
    let base := continued pick p minimum extra worker prior
    Certified bs p (relative base) ↔ MainCases bs p base worker ∧ OtherCases bs p prior := by
  intro base
  rw [absolute ok ready]
  constructor
  · intro clear
    constructor
    · intro x h zero rs o
      exact (atInput code entry (a := x) ⟨h.1,h.2.1⟩ rs _).mp (clear x h zero emptyObs rs o)
    intro x h zero φ other rs o
    have yes := clear x h zero φ rs o
    simpa only [base,continued,dif_neg other] using yes
  rintro ⟨main,other⟩ x h zero φ rs o
  by_cases hit : φ = emptyObs
  · subst φ
    exact (atInput code entry (a := x) ⟨h.1,h.2.1⟩ rs _).mpr (main x h zero rs o)
  simpa only [base,continued,dif_neg hit] using other x h zero φ hit rs o


#print axioms atInput
#print axioms splitInputs
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
