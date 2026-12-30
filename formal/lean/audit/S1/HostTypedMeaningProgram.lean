import HostTypedMeaningScheduled
import HostTypedProgramRelease

/-! The executable contracts and the regenerated statements use the
    same interpretation of the source definitions. Require this even
    for calls outside the entry point, including private functions. -/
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

def UnderGuards (bs : Bytes) (p : Schema.Program) (ids : List Nat)
    (r : Table) (drivers : Coverage.Drivers) (fid : Nat) :=
  WithFrames bs p ids drivers fid ∧
    @Typed.Clock.Package.Table (interpretation p r) bs p ids drivers

def ForDrivers (p : Schema.Program) (ids : List Nat) (fid : Nat)
    (result : Coverage.Drivers → Prop) : Prop :=
  (ids = [] ∧ ∀ drivers, result drivers) ∨
  (ids = [10] ∧ fid = 10 ∧ (∃ s, Typed.Detach.Opening p s) ∧
    ∀ size, 19 ≤ size → ∀ policy floor, result
      (relative (Observation.family (reference p policy floor size Raw.EchoBudget.worker))))

theorem guardedFrames (defs : WindowsMeaning.accepts p r = true)
    (scan : WindowsMeaning.Execution.scan p r ids = true) (ok : FramesCorrect bs p ids fid) :
    ForDrivers p ids fid (fun drivers => UnderGuards bs p ids r drivers fid) := by
  have both : ∀ drivers, WithFrames bs p ids drivers fid → UnderGuards bs p ids r drivers fid :=
    fun _ frame => ⟨frame,Typed.Clock.Package.guardedTable defs scan frame.1.1.1⟩
  rcases ok with ⟨rfl,ordinary⟩ | ⟨one,entry,first,service⟩
  · exact .inl ⟨rfl,fun d => both d (ordinary d)⟩
  exact .inr ⟨one,entry,first,fun size wide policy floor => both _ (service size wide policy floor)⟩

def runProgram (bs : Bytes) (depth budget n : Nat) :
    Option (Schema.Program × Packet × List Nat × Nat × Table) := do
  let (p,t,ids,i,r) ← program bs depth budget n
  guard (WindowsMeaning.Execution.scan p r ids)
  return (p,t,ids,i,r)

theorem runProgramIff :
    runProgram bs depth budget n = some (p,t,ids,fid,r) ↔
    program bs depth budget n = some (p,t,ids,fid,r) ∧ WindowsMeaning.Execution.scan p r ids = true := by
  simp only [runProgram,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,_,_,read,_,scan,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨read,scan⟩
  exact fun ⟨read,scan⟩ => ⟨_,_,_,_,_,read,(),scan,rfl,rfl,rfl,rfl,rfl⟩

theorem guardedSource (ok : runProgram bs depth budget n = some (p,t,ids,fid,r)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧
    p.entry = some fid ∧ ServiceRows.generate p = some t ∧
    (∃ m, Goal.Follows p m) ∧ Independent p t ∧
    (Generated.AllGoals p t → WindowsMeaning.Bounded.Exact p r t ∧
      ForDrivers p ids fid (fun d => UnderGuards bs p ids r d fid)) := by
  obtain ⟨read,scan⟩ := runProgramIff.mp ok
  obtain ⟨same,entry,gen,model,indep,proof⟩ := programSource read
  have found := (WindowsMeaning.Bounded.inspected (programIff.mp read).2.1).1
  have defs := (WindowsMeaning.inspected found).2.1
  refine ⟨same,entry,gen,model,indep,?_⟩
  intro goals
  exact ⟨(proof goals).1,guardedFrames defs scan (proof goals).2⟩

theorem guardedRelease
    (ok : checkedRelease bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid,r))
    (scan : WindowsMeaning.Execution.scan p r ids = true) :
    runProgram bs depth budget n = some (p,t,ids,fid,r) ∧ Generated.AllGoals p t ∧
    WindowsMeaning.Bounded.Exact p r t ∧
    ForDrivers p ids fid (fun d => UnderGuards bs p ids r d fid) := by
  obtain ⟨read,goals,_⟩ := checkedSource ok
  have run := runProgramIff.mpr ⟨read,scan⟩
  exact ⟨run,goals,(guardedSource run).2.2.2.2.2 goals⟩

#print axioms guardedFrames
#print axioms runProgramIff
#print axioms guardedSource
#print axioms guardedRelease
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
