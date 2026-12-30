import HostWorkerJointEarliest
import HostMixedReceiptListener

/-! Tie a checked public packet to a decoded listener launch.
    Prefix progress allows an infinite joint path. The stronger
    finite-execution result also requires ruling out such paths. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Finite
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster)
open Duration (ListenerRules)
open Listener
open Listener.Configured (activeAt)

variable {p : Schema.Program} {b d : Raw.Budget} {m : Mutex.Machine}
    {s t u : Joint} {i tag n k : Nat} {q w : Start} {ks : List Choice}
    {bs : List UInt8} {a : HostBox.Request emptyObs} {minimum slice : Nat}
    {xs : List Nat} {choice : Choice}

open Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open ServiceRows ServiceRows.Discharged.Binding
open QuestionText NativeProof
variable {observer base : List UInt8} {doc : Document} {packet : Packet}
    {ls : List Ukehi.Line} {rows : List EvidenceReplay.Bytes} {profile : String}

theorem atLaunch (hit : Signal.check bs a minimum slice b d [] = some (p,q,s)) :
    let driver := activeAt p a minimum slice b
    (∃ n, Execution bs p a q b d driver n) ↔
      (∀ n, before p b d driver n s = true) ∧ ¬ Infinite p b d driver s := by
  dsimp only
  rw [unbounded boundOrigin (Signal.rules hit) (Signal.limits hit).2]
  have path := (fromCore hit).2.2.2
  cases path
  exact executionExists hit

theorem published
    (table : Receipts.Listener.verify bs observer profile base rows = some (doc,p,packet,ls))
    {other : Schema.Program}
    (hit : Signal.check bs a minimum slice b d [] = some (other,q,s)) :
    let driver := activeAt p a minimum slice b
    other = p ∧ (∀ r, Raw.Represents bs r ↔ r = p) ∧
    (∃ m, Raw.Full.Goal.Follows p m) ∧ Discharged.Valid p packet ∧
    (∀ i f code, p.fns[i]? = some f → f.body = some code →
      Receipts.PublicBodies.Bound profile base rows doc p packet ls i f) ∧
    (∀ drivers m, Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Obligations p drivers ↔ @Parent m p drivers) ∧
    ((∀ n, before p b d driver n s = true) ↔
      ∀ plan v, play p b d driver s plan = some v →
        Ready p b d driver v ∧ Explained p b d driver v ∧ (Stuck p b d driver v → Ends p d driver v)) ∧
    ((∃ n, Execution bs p a q b d driver n) ↔
      (∀ n, before p b d driver n s = true) ∧ ¬ Infinite p b d driver s) := by
  have tab := (Receipts.Listener.checked table).1
  cases Option.some.inj ((fromCore hit).1.symm.trans tab.decoded)
  exact ⟨rfl,Raw.uniqueAt tab.decoded,tab.model,tab.valid,
    fun _ _ _ slot code => Receipts.Listener.body table slot code,
    Receipts.Listener.pending table,scheduled hit,atLaunch hit⟩

#print axioms atLaunch
#print axioms published
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Finite
