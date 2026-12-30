import HostScheduleResultSlots
import DataCarrierWindows

/-! Read the entry on the program whose clauses were proved. Each live
    prefix of the cooperative model preserves all waiting return payloads. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results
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
    {x y : Ofuda.Files.Ledger} {r : WindowsMeaning.Table}

variable {bsCore : List UInt8}

theorem sourceEntry
    (read : program bsCore depth budget n = some (programCore,tPacket,ids,fid,r)) :
    programCore.entry = some fid ∧ Registry.check bsCore n fid = some programCore := by
  obtain ⟨entry,_⟩ := framedIff.mp (programIff.mp read).1
  obtain ⟨checked,root,_⟩ := executableIff.mp entry
  exact entryChecked checked root

open Tasks.Selection.Terminal
variable [DecidableEq V]

theorem windows
    (ok : Raw.Full.Goal.Carriers.Live.windows bsCore = some (programCore,tPacket,ids,fid,r))
    (seed : Seed) (xs : List (Answer V))
    (live : (run cur programCore b c (initial cur programCore fid seed) xs).pool.stop = .live) :
    let z := run cur programCore b c (initial cur programCore fid seed) xs
    programCore.entry = some fid ∧ Generated.AllGoals programCore tPacket ∧
    ∃ entry ds t, Raw.beginAt cur programCore fid = some entry ∧ ds.length = 2 * xs.length ∧
      Replay (model cur programCore b) (Tasks.initial 0 ⟨entry,none⟩) ds (.running t) ∧
      Slots z t ∧ Delivery z.pool t ∧
      (∀ i tag job, t.tasks.read i = some (.live tag job) →
        tag = 0 ∧ job.reply = none ∧ z.stack i = some job.state) ∧
      ∀ q ∈ full z.pool, q.status.result ≠ none → z.stack q.status.id = none := by
  obtain ⟨source,_⟩ := Raw.Full.Goal.Carriers.Live.decided.mp ok
  obtain ⟨index,checked⟩ := sourceEntry source
  exact ⟨index,(Raw.Full.Goal.Carriers.Live.coreRows ok).2,complete checked seed xs live⟩

#print axioms sourceEntry
#print axioms windows
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results
