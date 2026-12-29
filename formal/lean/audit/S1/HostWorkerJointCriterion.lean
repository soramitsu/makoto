import HostWorkerJointPath

/-! Apply the exact bound and termination criteria at decoded
    handoffs and arbitrary checked prefixes. Existence of a depth
    does not provide a decision procedure for infinite executions. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Finite
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster)
open Duration (ListenerRules)
open Listener
open Listener.Configured (activeAt)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b d high big : Raw.Budget} {m : Mutex.Machine}
    {s t u : Joint} {i tag n k fee : Nat} {q w : Start} {ks : List Choice}
    {bs : List UInt8} {a : HostBox.Request emptyObs} {minimum slice : Nat}
variable {xs : List Nat} {choice : Choice}

theorem suffix (hit : Signal.check bs a minimum slice b d ks = some (p,q,s)) :
    let model := activeAt p a minimum slice b
    Tree.finish p b d model n s = true ↔ Complete p b d model s n :=
  exactComplete boundOrigin (Signal.rules hit) (Signal.limits hit).2

theorem source (hit : Signal.check bs a minimum slice b d [] = some (p,q,s)) :
    let model := activeAt p a minimum slice b
    Tree.finish p b d model n s = true ↔ Execution bs p a q b d model n := by
  refine ⟨execution hit,?_⟩
  intro checked
  have trace := (fromCore hit).2.2.2
  cases trace
  exact (suffix hit).mpr checked.schedules

theorem allDepths (hit : Signal.check bs a minimum slice b d ks = some (p,q,s)) :
    let model := activeAt p a minimum slice b
    (∃ n, Tree.finish p b d model n s = true) ↔
      AllReady p b d model s ∧ ¬ Infinite p b d model s :=
  someDepth boundOrigin (Signal.rules hit) (Signal.limits hit).2

theorem executionExists (hit : Signal.check bs a minimum slice b d [] = some (p,q,s)) :
    let model := activeAt p a minimum slice b
    (∃ n, Execution bs p a q b d model n) ↔
      AllReady p b d model (fresh q) ∧ ¬ Infinite p b d model (fresh q) := by
  have trace := (fromCore hit).2.2.2
  cases trace
  exact (exists_congr fun _ => (source hit).symm).trans (allDepths hit)

#print axioms suffix
#print axioms source
#print axioms allDepths
#print axioms executionExists
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Finite
