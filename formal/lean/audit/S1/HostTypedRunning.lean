import HostTypedShared
import HostTypedMeaningProgram

/-! The reference driver can change its slice after the program check.
    Each worker keeps the identities of the published counters. Their
    contents can change concurrently with the interpretation of a call. -/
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

def Running (bs : Bytes) (p : Schema.Program) (ids : List Nat)
    (r : Table) (drivers : Coverage.Drivers) (fid : Nat) :=
  WithShared bs p ids drivers fid ∧
    @Typed.Clock.Package.Table (interpretation p r) bs p ids drivers

theorem running (read : runProgram bs depth budget n = some (p,t,ids,fid,r))
    (goals : Generated.AllGoals p t) :
    ForDrivers p ids fid (fun d => Running bs p ids r d fid) := by
  have prog := (runProgramIff.mp read).1
  obtain ⟨entry,frames⟩ := framedIff.mp (programIff.mp prog).1
  have words := (frameInputs frames).2
  have checked := (executableIff.mp entry).1
  rcases ((guardedSource read).2.2.2.2.2 goals).2 with
    ⟨rfl,all⟩ | ⟨only,start,opening,service⟩
  · refine .inl ⟨rfl,fun d => ?_⟩
    obtain ⟨frame,table⟩ := all d
    exact ⟨⟨frame,SharedFrames.noHandoff frame.1.1⟩,table⟩
  subst fid
  refine .inr ⟨only,rfl,opening,?_⟩
  intro size wide policy floor
  have resized : inspect bs depth budget size = some (p,t,ids) :=
    exactSlice.mpr ⟨checked,.inr wide⟩
  obtain ⟨source,safe,ready⟩ := publicationFacts resized only
  obtain ⟨frame,table⟩ := service size wide policy floor
  exact ⟨⟨frame,SharedFrames.mixed source (words only) safe ready frame.1.1 frame.1.2⟩,table⟩

def Guarantees (bs : Bytes) (p : Schema.Program) (t : Packet) (ids : List Nat)
    (fid : Nat) (r : Table) :=
  Independent p t ∧ WindowsMeaning.Bounded.Exact p r t ∧
    ForDrivers p ids fid (fun d => Running bs p ids r d fid)

theorem byProgram (read : runProgram bs depth budget n = some (p,t,ids,fid,r)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some fid ∧
    ServiceRows.generate p = some t ∧ (∃ m, Goal.Follows p m) ∧
    (Generated.AllGoals p t → Guarantees bs p t ids fid r) := by
  obtain ⟨same,entry,made,model,closed,correct⟩ := guardedSource read
  exact ⟨same,entry,made,model,fun goals => ⟨closed,(correct goals).1,running read goals⟩⟩

theorem byRelease
    (ok : checkedRelease bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid,r))
    (scan : WindowsMeaning.Execution.scan p r ids = true) :
    runProgram bs depth budget n = some (p,t,ids,fid,r) ∧ Generated.AllGoals p t ∧
      Guarantees bs p t ids fid r := by
  obtain ⟨read,goals,_⟩ := guardedRelease ok scan
  exact ⟨read,goals,(byProgram read).2.2.2.2 goals⟩

#print axioms running
#print axioms byProgram
#print axioms byRelease
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
