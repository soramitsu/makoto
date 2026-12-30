import HostTypedEnforced
import HostTypedIndexCases

/-! Check read positions in the actual before and after views. Success
    supplies the postcondition through the same source proof. -/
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

def Reads (p : Schema.Program) (r : Table) : Prop :=
  ∀ {obs : HostLive.Machine.Obs} (a : HostBox.Request obs) f code out,
    p.fns[a.fid]? = some f → f.body = some code → Static.Admissible p f a.args →
    Refinements.Precondition (interpretation p r) p f a.args →
    HostReserve.enter p a = .success out →
    (∀ c ∈ f.requires, Specifications.Bounds.Safe p (interpretation p r)
      (Specifications.Bounds.before a.args) c.prop) ∧
    (∀ c ∈ f.ensures, Specifications.Bounds.Safe p (interpretation p r)
      (Specifications.Bounds.after f a.args out.memory.host.calls.live.store out.value) c.prop)

def indexed (p : Schema.Program) (r : Table) (ids : List Nat) : Bool :=
  scans p r ids && Specifications.Bounds.scan p r

theorem readCheck (read : sourceContracts bs depth budget n = some (p,t,ids,fid,r))
    (checked : Specifications.scan p r ids = true)
    (valid : Specifications.Bounds.scan p r = true) :
    Specifications.Bounds.check bs ids = some (p,r) := by
  have same := specCheck read checked
  simp [Specifications.Bounds.check,same,valid]
  rfl

theorem indexedProgram (ok : program bs depth budget n = some (p,t,ids,fid,r))
    (checks : indexed p r ids = true) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some fid ∧
    ServiceRows.generate p = some t ∧ (∃ m, Goal.Follows p m) ∧
    Control p fid ∧ ReturnedLengths p ∧
    (Generated.AllGoals p t → Enforced bs p t ids fid r ∧ Returns p r ∧ Reads p r) := by
  obtain ⟨checked,valid⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨same,entry,made,model,control,lengths,proof⟩ := enforcedProgram ok checked
  refine ⟨same,entry,made,model,control,lengths,fun goals =>
    ⟨(proof goals).1,(proof goals).2,?_⟩⟩
  simp only [scans,contracts,Bool.and_eq_true] at checked
  obtain ⟨⟨⟨exec,strict⟩,loan⟩,spec⟩ := checked
  have read := sourceContractsIff.mpr ⟨runProgramIff.mpr ⟨ok,exec⟩,strict⟩
  have bounds := readCheck read spec valid
  obtain ⟨_,_,_,_,_,_,proved⟩ := lifetimeSource read loan
  obtain ⟨_,fields⟩ := oneTable (proved goals)
  intro obs req f code out idx has good pre run
  have all := (fields req.next req.fid f code idx has req.args good pre).2 req.input
  have done := (all.1 req.budget obs req.world req.fuel req.oracle req.tape).2.1 out run
  exact ⟨fun _ mem => Specifications.Bounds.precondition bounds idx has good pre mem,
    fun _ mem => Specifications.Bounds.postcondition bounds idx has good pre run done mem⟩

theorem indexedRelease
    (ok : checkedRelease bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid,r))
    (checks : indexed p r ids = true) :
    program bs depth budget n = some (p,t,ids,fid,r) ∧ Generated.AllGoals p t ∧
    Control p fid ∧ ReturnedLengths p ∧ Enforced bs p t ids fid r ∧ Returns p r ∧ Reads p r := by
  obtain ⟨read,goals,_⟩ := checkedSource ok
  obtain ⟨_,_,_,_,control,lengths,proof⟩ := indexedProgram read checks
  exact ⟨read,goals,control,lengths,proof goals⟩

#print axioms readCheck
#print axioms indexedProgram
#print axioms indexedRelease
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
