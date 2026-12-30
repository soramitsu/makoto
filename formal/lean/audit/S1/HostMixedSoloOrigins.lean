import HostTaskSegmentSafety

/-! The allocation oracle supplied by an actual request can differ
    from the selected policy. Keep both when recovering the driver. -/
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

theorem actualOrigin (caller : Profiles.caller a)
    (rs : Machine.Tape emptyObs) :
    Origins p worker (Constructor.machine p (actual a o rs).budget o
      (continued pick p minimum extra worker prior emptyObs a)) := by
  rw [issued caller,constructors]
  have same := issuedAt (p := p) (pick := pick) (minimum := minimum) (extra := extra)
    (worker := worker) (prior := prior) caller a.budget.steps rs
  change configured pick p minimum extra worker prior emptyObs a = _ at same
  rw [same]
  exact combinedOrigin (p := p) (b := worker) (a := actual a (Profiles.selected pick a) rs)
    (depth := a.budget.depth) (k := a.budget.steps) (o := o)
    (minimum := minimum) (slice := extra+1)

theorem listedSafe (code : Mutex.Accept.Continuous.Duration.layout p = true)
    (entry : clearEntry p = true) (caller : Profiles.caller a)
    (rs : Machine.Tape emptyObs) (w : Mutex.Start) :
    let base := continued pick p minimum extra worker prior emptyObs a
    let driver := Constructor.machine p (actual a o rs).budget o base
    Safe driver (Tasks.initial 10 w) ↔ ByList p worker driver (Rounds.freshPool w) := by
  have law := rules (pick := pick) (minimum := minimum) (extra := extra) (worker := worker)
    (prior := prior) (o := o) code entry caller a.budget.steps rs
  exact Listener.Segments.listRule (actualOrigin (o := o) caller rs) law (Single.start w)


#print axioms actualOrigin
#print axioms listedSafe
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
