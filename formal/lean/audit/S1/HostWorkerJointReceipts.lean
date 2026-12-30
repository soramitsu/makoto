import HostWorkerJointSource
import HostMixedReceiptAgreement

/-! Bind the decoded scheduler entry and the independent ordered
    receipt reduction to one observer. The remaining claims stay
    universally quantified. The schedule result concerns one request. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Listener
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster freshPool)
open Mutex.Accept.Continuous.Duration (ListenerRules)
variable {m : Mutex.Machine} {s t u : Joint} {w : Start} {d : Raw.Budget}
    {k : Choice} {ks : List Choice} {xs : List Nat}
    {minimum slice : Nat} {a : HostBox.Request HostReserve.VC.Package.Echo.Parent.emptyObs}

open Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open ServiceRows ServiceRows.Discharged.Binding
open QuestionText QuestionText.Receipts
open NativeProof
variable {observer base : List UInt8} {doc : Document} {packet : Packet}
    {ls : List Ukehi.Line} {rows : List EvidenceReplay.Bytes} {profile : String} {cs : List EvidenceReplay.Cert}

theorem auditedParent (paired : QuestionText.pair bs observer .parent = some (doc,p,packet,ls))
    (two : version doc = .two) :
    audit bs observer = some (doc,p,packet,ls) := by
  obtain ⟨decoded,verified⟩ := QuestionText.paired.mp paired
  obtain ⟨_,_,gen,bind,printed⟩ := QuestionText.verified.mp verified
  have canonical := (QuestionText.certified paired).2.decoded
  have readBack : QuestionText.read (quick bs) (version doc) doc.inventory doc.printed =
      some (p,packet,ls) := by
    rw [two]
    exact readIff.mpr ⟨by rw [quickEq,canonical],gen,bind,printed⟩
  simp only [audit,decoded,Option.bind_eq_bind,Option.bind_some,readBack,Option.pure_def]

theorem joined (r : Additional)
    (paired : QuestionText.pair bs observer .parent = some (doc,p,packet,ls))
    (two : version doc = .two) (recorded : receive doc profile base rows = some cs)
    (hit : Signal.check bs a minimum slice b d [] = some (p,w,s))
    (ok : finish p b d (Configured.activeAt p a minimum slice b) n s = true) :
    Execution bs p a w b d (Configured.activeAt p a minimum slice b) n ∧
    (∀ other, QuestionText.Represents observer other ↔ other = doc) ∧
    (∀ model, @Ordered model p packet ↔ @Additional.Open r model p rows doc ls) ∧
    (∀ model, Raw.Full.Goal.Follows p model → @Additional.Open r model p rows doc ls) := by
  have exactRows := auditedParent paired two
  obtain ⟨document,printed⟩ := QuestionText.certified paired
  have reduced (model : Meaning) :
      @Ordered model p packet ↔ @Additional.Open r model p rows doc ls := by
    letI : Meaning := model
    exact r.services exactRows recorded two
  exact ⟨execution hit ok,document,reduced,fun model equations =>
    (reduced model).mp (printed.every model equations).1⟩


#print axioms auditedParent
#print axioms joined
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree
