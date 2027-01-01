import HostReapSource
import HostScheduleResultWindows

/-! Bind the reclamation trace and all its cuts to the original checked Core. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Reaping
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Coverage.Transcript.Startup
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Passage.Frontier.ListenerSteps.Balance.WindowsPair
open Raw.Full.Goal
open Raw.Full.Goal.WindowsMeaning
open NativeProof EvidenceReplay Generated

variable {bs xf yf prelude : Bytes} {xs ys : List Bytes} {programCore : Schema.Program}
    {depth budget slice n fid : Nat} {tPacket : Packet} {ids : List Nat}
    {r : WindowsMeaning.Table}

variable {bsCore : List UInt8}

open Tasks.Selection.Terminal
variable [DecidableEq V]

theorem reclaimed
    (ok : Raw.Full.Goal.Carriers.Live.windows bsCore = some (programCore,tPacket,ids,fid,r))
    (seed : Seed) (answers : List (Answer V))
    (live : (run cur programCore b c (initial cur programCore fid seed) answers).pool.stop = .live) :
    let start := initial cur programCore fid seed
    programCore.entry = some fid ∧ Generated.AllGoals programCore tPacket ∧
    ∃ entry ds k u, Raw.beginAt cur programCore fid = some entry ∧
      ds.length = 2*(answers.length+k) ∧
      Replay (machine cur programCore b) (Tasks.initial 0 ⟨entry,none⟩) ds (.running u) ∧
      CompleteTable (run cur programCore b c start answers) u ∧
      ∀ before rest, answers = before ++ rest →
        ∃ i j w, k = i+j ∧ Trace cur programCore b c start (first entry) before i w ∧
          CompleteTable (run cur programCore b c start before) w ∧
          Trace cur programCore b c (run cur programCore b c start before) w rest j u := by
  obtain ⟨source,_⟩ := Raw.Full.Goal.Carriers.Live.decided.mp ok
  obtain ⟨index,valid⟩ := sourceEntry source
  obtain ⟨entry,ds,k,u,found,size,trace,replay,complete⟩ := checked valid seed answers live
  refine ⟨index,(Raw.Full.Goal.Carriers.Live.coreRows ok).2,
    entry,ds,k,u,found,size,replay,complete,?_⟩
  intro before rest eq
  rw [eq] at trace
  exact cut trace

#print axioms reclaimed
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Reaping
