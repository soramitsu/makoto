import HostMixedReceiptServiceBranches
import HostEchoServeRows

/-! Select a fixed family of counterexample questions by the full
    parser, shift or connection row. Require a proof of the original
    claim and a separate replay of every generated scalar question
    with its original vector of weights. The package layer checks
    the receipt identity and its position in the transcript. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Misc
open NativeProof EvidenceReplay

namespace Projection

def service (p : Schema.Program) (g : Obligation) : Bool :=
  p.fns[7]?.any fun f =>
    f.name.modName == "main" && f.name.name == "serve_connection" &&
    (HostQuestions.projected p f).any fun rows =>
      EchoServeRows.layout (rows.mergeSort Obligation.before) &&
      rows.any fun r => decide (r.site = g.site ∧ r.cls = g.cls ∧ EchoRows.row r = EchoRows.row g)

def plan (p : Schema.Program) (g : Obligation) :
    Option (EvidenceSource.Selector × List Obligation) := do
  let r := EchoRows.row g
  match g.site, g.cls with
  | some 4, .invariantPreserved =>
    guard (r = EchoRows.Shift.row17)
    return (.copyStep,copyStep)
  | some 9, .postcondition =>
    guard (r = EchoRows.row0)
    return (.frames,rejectLength)
  | some 15, .invariantPreserved =>
    guard (r = EchoRows.row18)
    return (.guardedCalculation,decimalStep)
  | some 22, .invariantPreserved =>
    guard (WindowRows.applies g EchoServeRows.innerPreserved && service p g)
    return (.arithmeticClasses,preserved)
  | some 38, .overflow =>
    guard (WindowRows.applies g EchoServeRows.advance && service p g)
    return (.arithmeticClasses,advance)
  | some 48, .postcondition =>
    guard (r = EchoRows.row39)
    return (.frames,acceptedPort)
  | _, _ => none

def branch (g : Obligation) (w : Weights) : Bool :=
  (Raw.Full.Goal.Cert.question id (fun _ => true) 32 g).any fun q =>
    (MixedGoal.prepareSource q.decls q.claim q.premises 32 .disabled hints 16384).any fun pair =>
      MixedReceipt.check Raw.Full.Goal.Cert.Steps.checker 300000 pair.1 pair.2 [w]

theorem checked [Meaning] {p : Schema.Program} {g : Obligation} {w : Weights}
    (yes : branch g w = true) : g.Valid p := by
  simp only [branch,Option.any_eq_true,Prod.exists] at yes
  obtain ⟨q,read,width,rows,made,pass⟩ := yes
  apply Raw.Full.Goal.Cert.transfers read
  intro rho typed hyps
  exact MixedReceipt.checked_source _ _ _ _ _ _ _ width rows made _ _ _ pass rho typed hyps

def replay (p : Schema.Program) (raw : Bytes) (g : Ukehi.Claim) : Bool :=
  let q := dutyOf g
  (plan p q).any fun (tag,gs) => (EvidenceRead.read raw).any fun c =>
    decide (c.translation = tag ∧ c.parts = [] ∧ c.cuts = [] ∧ c.steps = [] ∧
      c.prepared = false ∧ EvidenceWire.canonical c = some raw ∧ gs.length = c.weights.length) &&
      admitted p q && (gs.zip c.weights).all fun (h,w) => branch h w

theorem replayed {p : Schema.Program} {raw : Bytes} {g : Ukehi.Claim}
    (ok : replay p raw g = true) :
    admitted p (dutyOf g) = true ∧ ∃ gs c,
      plan p (dutyOf g) = some (c.translation,gs) ∧
      EvidenceRead.read raw = some c ∧ EvidenceWire.canonical c = some raw ∧
      c.parts = [] ∧ c.cuts = [] ∧ c.steps = [] ∧ c.prepared = false ∧
      gs.length = c.weights.length ∧
      ∀ h w, (h,w) ∈ gs.zip c.weights → branch h w = true ∧ ∀ [Meaning], h.Valid p := by
  simp only [replay,Option.any_eq_true,Prod.exists,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true] at ok
  obtain ⟨tag,gs,shape,c,read,⟨⟨rfl,parts,cuts,steps,prep,canon,count⟩,proof⟩,all⟩ := ok
  refine ⟨proof,gs,c,shape,read,canon,parts,cuts,steps,prep,count,?_⟩
  intro h w mem
  have yes := all (h,w) mem
  exact ⟨yes,fun [_] => checked yes⟩

end Projection

def weighted : Modeled where
  check := Projection.replay
  sound := by
    intro p raw g ok m eqs
    letI : Meaning := m
    exact asDuty.mp (valid eqs (Projection.replayed ok).1)

def joined : Modeled := singles.add weighted

end Receipts.Misc

#print axioms Receipts.Misc.Projection.checked
#print axioms Receipts.Misc.Projection.replayed
#print axioms Receipts.Misc.joined
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
