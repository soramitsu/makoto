import HostTypedRunning
import HostTypedStatsTable
import HostTypedStreamWindows

/-! Actual field comparisons are part of the function contracts.
    The account of the cooperative control interpreter is separate.
    In particular, a terminal scheduler state need not be a return. -/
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

def contracts (p : Schema.Program) (r : Table) (ids : List Nat) :=
  WindowsMeaning.Execution.scan p r ids && WindowsMeaning.Refinements.scan p ids

def sourceContracts (bs : Bytes) (depth budget n : Nat) :
    Option (Schema.Program × Packet × List Nat × Nat × Table) := do
  let (p,t,ids,i,r) ← program bs depth budget n
  guard (contracts p r ids)
  return (p,t,ids,i,r)

theorem sourceContractsIff :
    sourceContracts bs depth budget n = some (p,t,ids,fid,r) ↔
    runProgram bs depth budget n = some (p,t,ids,fid,r) ∧
    WindowsMeaning.Refinements.scan p ids = true := by
  simp only [sourceContracts,runProgramIff,contracts,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Prod.exists,Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true]
  constructor
  · rintro ⟨_,_,_,_,_,read,_,⟨first,last⟩,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨⟨read,first⟩,last⟩
  exact fun ⟨⟨read,first⟩,last⟩ => ⟨_,_,_,_,_,read,(),⟨first,last⟩,rfl,rfl,rfl,rfl,rfl⟩

def Control (p : Schema.Program) (fid : Nat) :=
  ∀ {C V : Type} [DecidableEq V] (cur : Raw.Cursor C) (stackDepth : Nat)
      (codes : Codes V) (seed : Seed) (answers : Nat → Network.Answer V),
    Typed.Charge.Stream.Accounted cur p stackDepth codes fid seed answers

theorem sourceControl (ok : sourceContracts bs depth budget n = some (p,t,ids,fid,r)) :
    Control p fid := by
  obtain ⟨read,_⟩ := sourceContractsIff.mp ok
  have prog := (runProgramIff.mp read).1
  have exec := (framedIff.mp (programIff.mp prog).1).1
  obtain ⟨checked,entry,_⟩ := executableIff.mp exec
  intro C V inst cur stackDepth codes seed answers
  exact Typed.Charge.Stream.accounted (entryChecked checked entry).2 cur stackDepth codes seed answers

def Strict (bs : Bytes) (p : Schema.Program) (t : Packet) (ids : List Nat)
    (fid : Nat) (r : Table) :=
  Independent p t ∧ WindowsMeaning.Bounded.Exact p r t ∧
  ForDrivers p ids fid (fun d => Running bs p ids r d fid ∧
    Typed.Clock.Package.Fields (interpretation p r) bs p ids d)

theorem strictSource (ok : sourceContracts bs depth budget n = some (p,t,ids,fid,r)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some fid ∧
    ServiceRows.generate p = some t ∧ (∃ m, Goal.Follows p m) ∧
    Control p fid ∧ (Generated.AllGoals p t → Strict bs p t ids fid r) := by
  obtain ⟨read,scan⟩ := sourceContractsIff.mp ok
  obtain ⟨same,entry,made,model,proof⟩ := byProgram read
  refine ⟨same,entry,made,model,sourceControl ok,?_⟩
  intro goals
  obtain ⟨closed,exactClaims,drivers⟩ := proof goals
  refine ⟨closed,exactClaims,?_⟩
  rcases drivers with ⟨empty,all⟩ | ⟨one,index,opening,service⟩
  · exact .inl ⟨empty,fun d => ⟨all d,Typed.Clock.Package.fields scan (all d).2⟩⟩
  refine .inr ⟨one,index,opening,?_⟩
  intro size wide policy floor
  have both := service size wide policy floor
  exact ⟨both,Typed.Clock.Package.fields scan both.2⟩

theorem strictRelease
    (ok : checkedRelease bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid,r))
    (scan : contracts p r ids = true) :
    sourceContracts bs depth budget n = some (p,t,ids,fid,r) ∧ Generated.AllGoals p t ∧
    Control p fid ∧ Strict bs p t ids fid r := by
  obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp scan
  obtain ⟨read,goals,_⟩ := byRelease ok first
  have run := sourceContractsIff.mpr ⟨read,last⟩
  obtain ⟨_,_,_,_,control,proof⟩ := strictSource run
  exact ⟨run,goals,control,proof goals⟩

#print axioms sourceContractsIff
#print axioms sourceControl
#print axioms strictSource
#print axioms strictRelease
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
