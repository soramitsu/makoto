import HostWorkerCoopFault

/-! A single search covers every old and new source schedule from
    the decoded entry. The old driver preserves the location of each
    refusal. The new driver has a closed execution. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Reserve
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster)
open Duration (ListenerRules)
open Listener
open Listener.Configured (activeAt)
open Refill (atStep Extension)
open Refill.Automatic (largest prices)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b d high big : Raw.Budget} {m : Mutex.Machine}
    {s t u : Joint} {i tag n k fee : Nat} {q w : Start} {ks : List Choice}
    {bs : List UInt8} {a : HostBox.Request emptyObs} {minimum slice : Nat}

variable {cap listener : Nat}

theorem schedules
    (ok : search bs a minimum slice b d [] n cap listener = some (p,q,big,t)) :
    let old := activeAt p a minimum slice b
    let high := atStep d listener
    (∃ cost, cost ≤ big.steps+1 ∧
      ∀ plan v, Trace p b d old (fresh q) plan v →
        plan.length < n ∧
        ∀ i tag w why, v.pool.tasks.read i = some (.live tag w) →
          Tasks.Fire old v.pool i tag (old.dispatch w) (.fault why) →
          ExplainedAt p b d high old v i w why cost) ∧
    Execution bs p a q big high (activeAt p a minimum slice big) n := by
  obtain ⟨_,cost,trace,bound,all,_⟩ := (rechecked ok).original
  cases trace
  refine ⟨⟨cost,bound,?_⟩,(initialRun ok).2⟩
  intro plan v run
  obtain ⟨limit,review,_⟩ := all plan v run
  exact ⟨limit,fun _ _ _ _ live fire => review.fault boundOrigin live fire⟩

#print axioms schedules
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Reserve
