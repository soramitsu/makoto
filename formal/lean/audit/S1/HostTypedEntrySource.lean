import HostTypedEntryEquivalence
import HostTypedExposedPaths

/-! The public rule uses the same relation at entry and at return.
    The decision on inputs is available without a certificate for the
    body. Only the guarantee needs the generated obligations. -/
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

def Boundary (p : Schema.Program) (r : Table) : Prop :=
  ∀ (i : Nat) f code args, p.fns[i]? = some f → f.body = some code →
    Static.Admissible p f args → Goal.Within p f args →
    let start := Specifications.Bounds.before args
    let m := interpretation p r
    (Refinements.Precondition m p f args ↔ Exposed.Pass p m start f.requires) ∧
    (¬Refinements.Precondition m p f args ↔ ∃ j v, Exposed.Stop p m start f.requires j v)

def Contract (p : Schema.Program) (r : Table) : Prop :=
  ∀ {obs : Machine.Obs} (req : HostBox.Request obs) f code,
    p.fns[req.fid]? = some f → f.body = some code → Static.Admissible p f req.args →
    Goal.Within p f req.args →
    Exposed.Pass p (interpretation p r) (Specifications.Bounds.before req.args) f.requires →
    ∀ out, HostReserve.enter p req = .success out →
      Holds p r (Specifications.Bounds.after f req.args out.memory.host.calls.live.store out.value) f.ensures

theorem boundary (ok : program bs depth budget n = some (p,t,ids,fid,r))
    (checks : Evaluations.calls p r ids = true) : Boundary p r := by
  have order := (Evaluations.source ok checks).2.2.2.2.2.2.1.1
  simp only [Evaluations.calls,indexed,scans,contracts,Bool.and_eq_true] at checks
  obtain ⟨⟨⟨⟨⟨_,scan⟩,_⟩,_⟩,_⟩,_⟩ := checks
  intro i f code args idx has good short
  have shapes := Refinements.atBody scan idx has
  have read := order i f code args idx has good
  exact ⟨⟨fun pre => Exposed.passing shapes idx good pre read,
    Exposed.necessary shapes idx good short⟩,Exposed.rejected shapes idx good short read⟩

theorem follows (edge : Boundary p r) (verified : Truth p r) : Contract p r := by
  intro obs req f code idx has good short initial out run
  have pre := (edge req.fid f code req.args idx has good short).1.mpr initial
  exact (verified req f code out idx has good pre run).2

theorem contract (ok : program bs depth budget n = some (p,t,ids,fid,r))
    (checks : Evaluations.calls p r ids = true) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ ServiceRows.generate p = some t ∧ Boundary p r ∧
    (Generated.AllGoals p t → Enforced bs p t ids fid r ∧ Contract p r) := by
  obtain ⟨same,_,made,_⟩ := Evaluations.source ok checks
  have edge := boundary ok checks
  refine ⟨same,made,edge,fun goals => ?_⟩
  obtain ⟨enforced,_,truth⟩ := generated ok checks goals
  exact ⟨enforced,follows edge truth⟩

open CoreVC.Native
theorem archived {target : Single.Target} {file : Bytes} {rows : List Bytes} {h : Ofuda.Files.Ledger}
    (ok : Single.check target bs prelude file rows depth budget n = some (p,t,ids,fid,r,h)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ ServiceRows.generate p = some t ∧
    Generated.AllGoals p t ∧ Boundary p r ∧ Enforced bs p t ids fid r ∧ Contract p r := by
  obtain ⟨read,checks,_⟩ := Single.checked.mp ok
  obtain ⟨same,made,edge,prove⟩ := contract read checks
  have goals := (release ok).2.2.1
  exact ⟨same,made,goals,edge,prove goals⟩

#print axioms boundary
#print axioms follows
#print axioms contract
#print axioms archived
end Uniform
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
