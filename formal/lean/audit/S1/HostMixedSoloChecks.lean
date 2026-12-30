import HostTaskSegmentRelease

/-! Use a finite tree to refute a proposed driver. Equal entry
    policies produce the very machine installed by the byte replay,
    even though the policy cannot inspect a reply tape. -/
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
open Listener.Segments (ByList)
open Mutex.Accept.Continuous.Signal (Origins combinedOrigin)
variable {pick : Profiles.Policy} {minimum extra : Nat} {worker : Raw.Budget}
    {a : HostReserve.VC.Input} {prior : Drivers}

open Listener.Configured (activeAt)
variable {rs : Machine.Tape emptyObs}

theorem sameMachine (caller : Profiles.caller a) (same : Profiles.selected pick a = o) :
    Constructor.machine p (actual a o rs).budget o
      (continued pick p minimum extra worker prior emptyObs a) =
        activeAt p (actual a o rs) minimum (extra+1) worker := by
  rw [issued caller,constructors]
  have eq := issuedAt (p := p) (pick := pick) (minimum := minimum) (extra := extra)
    (worker := worker) (prior := prior) caller a.budget.steps rs
  rw [same] at eq
  change configured pick p minimum extra worker prior emptyObs a = _ at eq
  rw [eq]
  rfl

def finiteResult (p : Schema.Program) (req : HostBox.Request emptyObs)
    (base : Mutex.Machine) (worker : Raw.Budget) : Dispatch.Result emptyObs → Prop
  | .ordinary (.success _) => True
  | .ordinary (.rejected why ..) => why = .limit
  | .handoff w =>
    let driver := Constructor.machine p req.budget req.oracle base
    ∀ n, Listener.Segments.test p worker driver n (Rounds.freshPool w) = true

theorem finiteInput (code : Mutex.Accept.Continuous.Duration.layout p = true)
    (entry : clearEntry p = true) (caller : Profiles.caller a)
    (rs : Machine.Tape emptyObs) (out : Dispatch.Result emptyObs) :
    let req := actual a o rs
    let base := continued pick p minimum extra worker prior emptyObs a
    Runtime p req base out ↔ finiteResult p req base worker out := by
  cases out with
  | ordinary x => cases x <;> exact Iff.rfl
  | handoff w =>
    have law := rules (pick := pick) (minimum := minimum) (extra := extra) (worker := worker)
      (prior := prior) (o := o) code entry caller a.budget.steps rs
    have id : (actual a o rs).fid = 10 := caller.1
    simp only [Runtime,finiteResult,id]
    exact Listener.Segments.testAll (actualOrigin (o := o) caller rs) law (Single.start w)


#print axioms sameMachine
#print axioms finiteInput
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
