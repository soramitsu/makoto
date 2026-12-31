import HostTypedDurationSource

/-! Compare the measured scheduler deadline to the universal
    bound. Missing answers remain distinguishable from a short
    budget. A successful measurement checks an attained exit. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept Mutex.Accept.Continuous
namespace Deadlines
open Makoto.S1.Cooperative.Network
open Passage.Frontier
open HostReserve.VC (actual)
variable {p : Schema.Program} {worker caller : Raw.Budget}
    {level minimum slice : Nat} {m : Mutex.Machine} {o : Heap.Oracle}
    {obs : Machine.Obs} {x : Node obs} {pick : Profiles.Policy}
    {a : HostReserve.VC.Input} {bs : List UInt8} {ids : List Nat} {fid : Nat}
    {drivers : Coverage.Drivers} {test : Raw.Full.Value → Prop}

open Tasks.Selection.Terminal
open Tasks.Duration
variable {r : Mutex.Table} {k : Nat} {accept : Raw.Full.Value → Bool}

theorem measured (law : Signal.Origins p worker m)
    (valid : r.tasks.Valid (fun _ _ => True)) :
    let d := Interrupt.driver p level minimum slice worker m
    let ask := fun n => Search.judge d (replies d p worker) accept n (.running r)
    (∃ v, ask k = some v) ∧ (ask k = some true ↔
      Tasks.Bound.finishes d (fun v => accept v = true) k (.running r)) := by
  intro d ask
  have choices : ∀ q, Sources p worker q (d.dispatch q) := fun _ => origins law
  have issued := precise choices
  have rows : Search.Bounded (.running r : Tasks.State Mutex.Start Raw.Full.Value Raw.Full.Fault) :=
    valid
  obtain ⟨flag,read⟩ := Search.total issued rows (fun _ _ => supported choices) accept k
  exact ⟨⟨flag,read⟩,Search.accepted issued rows,fun done =>
    read.trans (congrArg some (Search.required issued rows read done))⟩

theorem tight (law : Signal.Origins p worker m) (valid : r.tasks.Valid (fun _ _ => True)) :
    let d := Interrupt.driver p level minimum slice worker m
    let ask := fun n => Search.judge d (replies d p worker) accept n (.running r)
    ask k = some false → ask (k+1) = some true →
      (∀ n, ask n = some true ↔ k < n) ∧
      ∃ v, Tasks.Duration.Path d (k+1) (.running r) (.exit v) ∧ accept v = true := by
  intro d ask no yes
  have eq (n : Nat) : ask n = some true ↔
      Tasks.Bound.finishes d (fun v => accept v = true) n (.running r) :=
    (measured (k := n) law valid).2
  have done := (eq _).mp yes
  have least (n : Nat) (h : Tasks.Bound.finishes d (fun v => accept v = true) n (.running r)) :
      k+1 ≤ n := Nat.lt_of_not_ge fun le => by
    cases no.symm.trans ((eq _).mpr (Tasks.Duration.more h le))
  exact ⟨fun n => (eq n).trans ⟨least n,Tasks.Duration.more done⟩,
    Tasks.Duration.longest (Tasks.Duration.correct (test := fun v => accept v = true)
      ⟨_,done⟩) done least⟩

#print axioms measured
#print axioms tight
end Deadlines
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
