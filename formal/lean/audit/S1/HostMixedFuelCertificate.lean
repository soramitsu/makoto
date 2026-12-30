import HostMixedFuelWindow
import HostMixedPrintedPair
import HostMixedListenerProgress

/-! Join the observer and Core checks to the outstanding obligations.
    Verifying the published questions still leaves the scheduler,
    other listener paths and unrecorded inputs to establish. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Ceiling
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC (actual)
variable {o : Heap.Oracle} {req : HostBox.Request obs} {q : Node obs}
    {f : Schema.Func} {c : Raw.Config Raw.Window} {t : Store}

open ServiceRows
open ServiceRows.Discharged.Binding
open Answers.Prefix
variable {pick : Profiles.Policy} {minimum extra : Nat} {worker : Raw.Budget}

theorem certificate (ok : echo bs = some p) (ready : check p = true)
    (room : 57 ≤ minimum) (paid : 13 ≤ extra+1) (pick : Profiles.Policy)
    (worker : Raw.Budget) (prior : Drivers) :
    let base := serviceAt pick p minimum extra worker prior
    Certified bs p (relative base) ↔
      (LaterCases pick bs p minimum extra worker ∧ Fallback pick bs p base) ∧
        Tests bs p base :=
  (retryCertificate ok ready room paid pick worker prior).trans
    (and_congr Iff.rfl (allClocks (Transcript.checked ok).1))

theorem linked {observer : List UInt8} {doc : QuestionText.Document}
    {packet : Packet} {ls : List Ukehi.Line}
    (paired : QuestionText.pair bs observer .parent = some (doc,p,packet,ls))
    (ready : check p = true) (room : 57 ≤ minimum) (paid : 13 ≤ extra+1)
    (pick : Profiles.Policy) (worker : Raw.Budget) (prior : Drivers) :
    let base := serviceAt pick p minimum extra worker prior
    (∀ other, QuestionText.Represents observer other ↔ other = doc) ∧
    QuestionText.Evidence bs .parent p packet doc.inventory ls doc.printed ∧
    (Certified bs p (relative base) ↔
      (LaterCases pick bs p minimum extra worker ∧ Fallback pick bs p base) ∧ Tests bs p base) := by
  obtain ⟨exactDoc,verified⟩ := QuestionText.certified paired
  have accepted := (QuestionText.verified.mp (QuestionText.paired.mp paired).2).2.1
  exact ⟨exactDoc,verified,certificate accepted ready room paid pick worker prior⟩


#print axioms certificate
#print axioms linked
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Ceiling
