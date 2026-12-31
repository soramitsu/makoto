import HostTypedExposedTrue

/-! Tie the single guarded clause relation to the original bytes on
    the generator side and then to either platform's one-file check. -/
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

namespace Uniform
open Specifications.Bounds

def Truth (p : Schema.Program) (r : Table) : Prop :=
  ∀ {obs : Machine.Obs} (a : HostBox.Request obs) f code out,
    p.fns[a.fid]? = some f → f.body = some code → Static.Admissible p f a.args →
    Refinements.Precondition (interpretation p r) p f a.args →
    HostReserve.enter p a = .success out →
    Holds p r (Specifications.Bounds.before a.args) f.requires ∧
    Holds p r (Specifications.Bounds.after f a.args out.memory.host.calls.live.store out.value) f.ensures

theorem generated (ok : program bs depth budget n = some (p,t,ids,fid,r))
    (checks : Evaluations.calls p r ids = true) (goals : Generated.AllGoals p t) :
    Enforced bs p t ids fid r ∧ Returns p r ∧ Truth p r := by
  obtain ⟨_,_,_,_,_,_,_,proved⟩ := Evaluations.source ok checks
  obtain ⟨evidence,typed,ordinary⟩ := proved goals
  simp only [Evaluations.calls,indexed,scans,contracts,Bool.and_eq_true] at checks
  obtain ⟨⟨⟨⟨⟨exec,strict⟩,loan⟩,_⟩,_⟩,_⟩ := checks
  have read := sourceContractsIff.mpr ⟨runProgramIff.mpr ⟨ok,exec⟩,strict⟩
  obtain ⟨_,_,_,_,_,_,proof⟩ := lifetimeSource read loan
  obtain ⟨_,fields⟩ := oneTable (proof goals)
  refine ⟨evidence,typed,?_⟩
  intro obs req f code out idx has good pre run
  have all := (fields req.next req.fid f code idx has req.args good pre).2 req.input
  have done := (all.1 req.budget obs req.world req.fuel req.oracle req.tape).2.1 out run
  obtain ⟨start,stop⟩ := ordinary req f code out idx has good pre run
  exact ⟨initial (typed req f code out idx has good pre run) pre start, final done stop⟩

open CoreVC.Native
theorem release {target : Single.Target} {file : Bytes} {rows : List Bytes} {h : Ofuda.Files.Ledger}
    (ok : Single.check target bs prelude file rows depth budget n = some (p,t,ids,fid,r,h)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ ServiceRows.generate p = some t ∧
    Generated.AllGoals p t ∧ Enforced bs p t ids fid r ∧ Returns p r ∧ Truth p r := by
  obtain ⟨read,checks,_⟩ := Single.checked.mp ok
  obtain ⟨same,_,made,_,_,goals,_⟩ := Single.source ok
  exact ⟨same,made,goals,generated read checks goals⟩

#print axioms generated
#print axioms release
end Uniform
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
