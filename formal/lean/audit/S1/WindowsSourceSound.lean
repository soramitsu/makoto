import WindowsSourceGoals
import HostGrantedCoreScheduled
import HostProjectedOrdinaryBodiesPackage
import HostReapSource
import HostScheduleResultWindows

/-! From the regenerated public claims to behavior of the decoded
    program. This theorem is for the admitted Windows fragment. The
    statement of correctness contains neither a solver nor a packet. -/
namespace Makoto.S1.WindowsSource
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Coverage.Transcript.Startup
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Passage.Frontier.ListenerSteps.Balance
open WindowsPair WindowsMeaning Carriers Carriers.Live
open NativeProof EvidenceReplay
open Erased.Interleaved.Table.Compound.Recursive
open HostReserve.Projected
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {bs : List UInt8} {p : Schema.Program} {t : Packet} {ids : List Nat} {fid : Nat}
    {r : WindowsMeaning.Table}

open Handles.Metered
open Cooperative Cooperative.Network Registry.Simulation.Results.Reaping
open Tasks.Selection.Terminal

def Calls (bs : List UInt8) (p : Schema.Program) (ids : List Nat) (r : WindowsMeaning.Table)
    (m : Meaning) :=
  ∀ i f code, p.fns[i]? = some f → f.body = some code →
    ((i ∈ ids ∧ f.requires = [] ∧ f.ensures = []) ∨
     (i ∉ ids ∧ ∀ args, Static.Admissible p f args → Within p f args →
       @OrdinaryBodies.Decision m bs p r i f args))

def CooperativeRuns (p : Schema.Program) (fid : Nat) :=
  ∀ (C V : Type) [DecidableEq V] (cur : Raw.Cursor C) (b : Raw.Budget)
    (c : Codes V) (seed : Seed) (answers : List (Network.Answer V)),
    let start := Network.initial cur p fid seed
    let out := Network.run cur p b c start answers
    out.pool.stop = .live →
    ∃ entry ds k u, Raw.beginAt cur p fid = some entry ∧ ds.length = 2*(answers.length+k) ∧
      Trace cur p b c start (Registry.Simulation.first entry) answers k u ∧
      Replay (machine cur p b) (Tasks.initial 0 ⟨entry,none⟩) ds (.running u) ∧ CompleteTable out u

def Correct (bs : List UInt8) (p : Schema.Program) :=
  Raw.decodeAll bs = some p ∧ (∀ q, Raw.Represents bs q ↔ q = p) ∧
  ∃ ids fid r, p.entry = some fid ∧ FramesCorrect bs p ids fid ∧
    Uniform.Boundary p r ∧ Single.Recursive p r ∧ Returns p r ∧
    (∃ m, OrdinaryBodies.Transports p r m ∧ Calls bs p ids r m) ∧
    Scheduler bs p ids fid ∧ CooperativeRuns p fid

theorem sound (read : translate bs = some (p,t,ids,fid,r)) :
    AllGoals p t → Correct bs p := by
  intro goals
  obtain ⟨judgment,partition⟩ := obligations read goals
  obtain ⟨decoded,unique,entry,_,_,boundary,m,meaning,every⟩ :=
    OrdinaryBodies.packageOfJudgment judgment
  obtain ⟨_,_,_,_,_,_,_,_,_,recursive,frames,_,returns,_⟩ :=
    Established.package judgment.1
  refine ⟨decoded,unique,ids,fid,r,entry,frames,boundary,recursive,returns,
    ⟨m,meaning,?_⟩,scheduled judgment.1 partition,?_⟩
  · intro i f code atId has
    rcases (every i f code atId has).2 with task | ⟨mem,runs⟩
    · exact .inl task
    exact .inr ⟨(OrdinaryBodies.member.mp mem).2.2,runs⟩
  intro C V inst cur b c seed answers start out live
  have valid := (Cooperative.Network.Registry.Simulation.Results.sourceEntry
    judgment.1.1).2
  exact Registry.Simulation.Results.Reaping.checked valid seed answers live

#print axioms sound
end Makoto.S1.WindowsSource
