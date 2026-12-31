import HostTypedReadCalls

/-! Derive both judgments from the same program, including the
    checks on the original definition bodies. No argument list,
    definition environment or postcondition is an input to the rule. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept.Continuous
namespace Passage.Frontier.ListenerSteps.Balance
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated
open NativeProof EvidenceReplay Ukehi
open Makoto.S1.Cooperative Makoto.S1.Cooperative.Network

namespace WindowsPair
variable {bs xf yf prelude : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat} {x y : Ofuda.Files.Ledger}

open Raw.Full.Goal.WindowsMeaning
variable {r : Table}

namespace Evaluations

def calls (p : Schema.Program) (r : Table) (ids : List Nat) :=
  indexed p r ids && Specifications.Demands.scan p r

theorem inspected (ok : program bs depth budget n = some (p,t,ids,fid,r))
    (checks : calls p r ids = true) :
    Specifications.Demands.check bs ids = some (p,r) := by
  simp only [calls,indexed,scans,contracts,Bool.and_eq_true] at checks
  obtain ⟨⟨⟨⟨⟨exec,strict⟩,_⟩,spec⟩,valid⟩,defs⟩ := checks
  have read := sourceContractsIff.mpr ⟨runProgramIff.mpr ⟨ok,exec⟩,strict⟩
  have checked := readCheck read spec valid
  simp [Specifications.Demands.check,checked,defs]
  rfl

def Domain (p : Schema.Program) (r : Table) : Prop :=
  BeforeCall p r ∧ AfterCall p r ∧ Specifications.Bounds.Uses p (interpretation p r)

theorem source (ok : program bs depth budget n = some (p,t,ids,fid,r))
    (checks : calls p r ids = true) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some fid ∧
    ServiceRows.generate p = some t ∧ (∃ m, Goal.Follows p m) ∧
    Control p fid ∧ ReturnedLengths p ∧ Domain p r ∧
    (Generated.AllGoals p t → Enforced bs p t ids fid r ∧ Returns p r ∧ Truth p r) := by
  have tested := (Bool.and_eq_true_iff.mp checks).1
  obtain ⟨same,entry,made,model,control,lengths,_⟩ := indexedProgram ok tested
  obtain ⟨initial,final,correct⟩ := fromProgram ok tested
  exact ⟨same,entry,made,model,control,lengths,
    ⟨initial,final,Specifications.Bounds.uses (inspected ok checks)⟩,correct⟩

theorem paired
    (ok : checkedRelease bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid,r))
    (checks : calls p r ids = true) :
    Domain p r ∧ Generated.AllGoals p t ∧ Control p fid ∧ ReturnedLengths p ∧
    Enforced bs p t ids fid r ∧ Returns p r ∧ Truth p r := by
  obtain ⟨read,goals,_⟩ := checkedSource ok
  obtain ⟨_,_,_,_,control,lengths,domain,proved⟩ := source read checks
  exact ⟨domain,goals,control,lengths,proved goals⟩

#print axioms inspected
#print axioms source
#print axioms paired
end Evaluations
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
