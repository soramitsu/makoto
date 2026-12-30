import HostTypedSpans
import HostTypedStrict
import HostTypedExit

/-! Include mutable slice lengths at successful returns, and the
    settlement of both shared handles on the zero exit path. Neither
    conclusion needs another application of the receipt checker. -/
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

def ReturnedLengths (p : Schema.Program) :=
  ∀ {obs : HostLive.Machine.Obs} (a : HostBox.Request obs) f code out,
    p.fns[a.fid]? = some f → f.body = some code → Static.Admissible p f a.args →
    HostReserve.enter p a = .success out →
      Goal.Spans p f a.args out.memory.host.calls.live.store

def Lifetime (bs : Bytes) (p : Schema.Program) (t : Packet) (ids : List Nat)
    (fid : Nat) (r : Table) :=
  Independent p t ∧ WindowsMeaning.Bounded.Exact p r t ∧
  ForDrivers p ids fid (fun d => Running bs p ids r d fid ∧
    Typed.Clock.Package.Fields (interpretation p r) bs p ids d ∧ ExitFrames.After bs p d fid)

theorem lifetimeSource
    (ok : sourceContracts bs depth budget n = some (p,t,ids,fid,r))
    (loans : LoanLengths.scan p = true) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some fid ∧
    ServiceRows.generate p = some t ∧ (∃ m, Goal.Follows p m) ∧
    Control p fid ∧ ReturnedLengths p ∧ (Generated.AllGoals p t → Lifetime bs p t ids fid r) := by
  obtain ⟨same,entry,made,model,control,proof⟩ := strictSource ok
  refine ⟨same,entry,made,model,control,?_,?_⟩
  · intro obs a f code out idx body good run
    exact LoanLengths.spans loans idx body good run
  intro goals
  obtain ⟨closed,exactClaims,drivers⟩ := proof goals
  refine ⟨closed,exactClaims,?_⟩
  rcases drivers with ⟨rfl,all⟩ | ⟨one,index,opening,service⟩
  · refine .inl ⟨rfl,fun d => ?_⟩
    obtain ⟨run,fields⟩ := all d
    exact ⟨run,fields,ExitFrames.noHandoff run.1.1.1.1⟩
  subst fid
  refine .inr ⟨one,rfl,opening,?_⟩
  intro size wide policy floor
  have prog := (runProgramIff.mp (sourceContractsIff.mp ok).1).1
  have exec := (framedIff.mp (programIff.mp prog).1).1
  have resized : inspect bs depth budget size = some (p,t,ids) :=
    exactSlice.mpr ⟨(executableIff.mp exec).1,.inr wide⟩
  obtain ⟨source,safe,ready⟩ := publicationFacts resized one
  obtain ⟨run,fields⟩ := service size wide policy floor
  exact ⟨run,fields,ExitFrames.mixed source safe ready run.1.1.1.1 run.1.1.2 run.1.2⟩

theorem lifetimeRelease
    (ok : checkedRelease bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid,r))
    (scan : contracts p r ids = true) (loans : LoanLengths.scan p = true) :
    sourceContracts bs depth budget n = some (p,t,ids,fid,r) ∧ Generated.AllGoals p t ∧
    Control p fid ∧ ReturnedLengths p ∧ Lifetime bs p t ids fid r := by
  obtain ⟨read,goals,_⟩ := strictRelease ok scan
  obtain ⟨_,_,_,_,control,returned,proof⟩ := lifetimeSource read loans
  exact ⟨read,goals,control,returned,proof goals⟩

#print axioms lifetimeSource
#print axioms lifetimeRelease
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
