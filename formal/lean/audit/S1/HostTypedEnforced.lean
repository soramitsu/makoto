import HostTypedRefusal
import HostTypedSpecReturn

/-! Carry refusal accounting through the checked source entry for
    every allowed slice. The transfer to returned clauses below does
    not require the host to supply any expression valuation. -/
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

def Enforced (bs : Bytes) (p : Schema.Program) (t : Packet) (ids : List Nat)
    (fid : Nat) (r : Table) :=
  Independent p t ∧ WindowsMeaning.Bounded.Exact p r t ∧
  ForDrivers p ids fid (fun d => WithRefusal bs p ids d fid ∧
    Typed.Clock.Package.Fields (interpretation p r) bs p ids d)

theorem refusedSource (ok : sourceContracts bs depth budget n = some (p,t,ids,fid,r))
    (loans : LoanLengths.scan p = true) (goals : Generated.AllGoals p t) :
    Enforced bs p t ids fid r := by
  obtain ⟨_,_,_,_,_,_,proved⟩ := lifetimeSource ok loans
  obtain ⟨closed,all,drivers⟩ := proved goals
  refine ⟨closed,all,?_⟩
  rcases drivers with ⟨rfl,any⟩ | ⟨one,index,opening,service⟩
  · refine .inl ⟨rfl,fun d => ?_⟩
    obtain ⟨run,fields,exits⟩ := any d
    exact ⟨⟨⟨run.1,exits⟩,RefusalFrames.noHandoff run.1.1.1.1⟩,fields⟩
  subst fid
  refine .inr ⟨one,rfl,opening,?_⟩
  intro size wide policy floor
  have prog := (runProgramIff.mp (sourceContractsIff.mp ok).1).1
  have exec := (framedIff.mp (programIff.mp prog).1).1
  have resized : inspect bs depth budget size = some (p,t,ids) :=
    exactSlice.mpr ⟨(executableIff.mp exec).1,.inr wide⟩
  obtain ⟨_,safe,_⟩ := publicationFacts resized one
  obtain ⟨run,fields,exits⟩ := service size wide policy floor
  exact ⟨⟨⟨run.1,exits⟩,RefusalFrames.mixed safe run.1.1.1.1 run.1.1.1.2 run.1.2⟩,fields⟩

def Returns (p : Schema.Program) (r : Table) : Prop :=
  ∀ {obs : HostLive.Machine.Obs} (a : HostBox.Request obs) f code out,
    p.fns[a.fid]? = some f → f.body = some code → Static.Admissible p f a.args →
    Refinements.Precondition (interpretation p r) p f a.args →
    HostReserve.enter p a = .success out → TypedReturn p r a f out

def scans (p : Schema.Program) (r : Table) (ids : List Nat) : Bool :=
  contracts p r ids && LoanLengths.scan p && Specifications.scan p r ids

theorem enforcedProgram (ok : program bs depth budget n = some (p,t,ids,fid,r))
    (checks : scans p r ids = true) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some fid ∧
    ServiceRows.generate p = some t ∧ (∃ m, Goal.Follows p m) ∧
    Control p fid ∧ ReturnedLengths p ∧
    (Generated.AllGoals p t → Enforced bs p t ids fid r ∧ Returns p r) := by
  simp only [scans,contracts,Bool.and_eq_true] at checks
  obtain ⟨⟨⟨exec,strict⟩,loan⟩,spec⟩ := checks
  have read := sourceContractsIff.mpr ⟨runProgramIff.mpr ⟨ok,exec⟩,strict⟩
  obtain ⟨same,entry,made,model,control,lengths,_⟩ := lifetimeSource read loan
  refine ⟨same,entry,made,model,control,lengths,fun goals => ⟨refusedSource read loan goals,?_⟩⟩
  intro obs a f code out idx body good pre run
  exact contractReturn read loan spec goals idx body good pre run

theorem enforcedRelease
    (ok : checkedRelease bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid,r))
    (checks : scans p r ids = true) :
    program bs depth budget n = some (p,t,ids,fid,r) ∧ Generated.AllGoals p t ∧
    Control p fid ∧ ReturnedLengths p ∧ Enforced bs p t ids fid r ∧ Returns p r := by
  obtain ⟨read,goals,_⟩ := checkedSource ok
  obtain ⟨_,_,_,_,control,lengths,proof⟩ := enforcedProgram read checks
  exact ⟨read,goals,control,lengths,proof goals⟩

#print axioms refusedSource
#print axioms enforcedProgram
#print axioms enforcedRelease
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
