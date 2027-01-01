import HostScheduleResultFirstDelivery
import HostScheduleResultWindows

/-! Use one Core input for the goals, entry and cooperative join transfer. -/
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
    {r : WindowsMeaning.Table}

variable {bsCore : List UInt8}

variable [DecidableEq V] {j : Thread Unit V}

theorem windowsTransfer
    (ok : Raw.Full.Goal.Carriers.Live.windows bsCore = some (programCore,tPacket,ids,fid,r))
    (seed : Seed) (before rest : List (Answer V))
    (arrived : run cur programCore b c (initial cur programCore fid seed) before = x)
    (seen : x.stack x.pool.current.id = some y)
    (worker : x.pool.current.id ≠ 1) (found : waitingFor x.pool = some j)
    (done : (event cur programCore b x.pool a y).status = .returned)
    (live : (run cur programCore b c x (a :: rest)).pool.stop = .live) :
    let z := tick cur programCore b c x a
    programCore.entry = some fid ∧ Generated.AllGoals programCore tPacket ∧
    Handed cur programCore b x z j a.value fid before.length ∧
    (Delivered z.pool j.status.id a.value ∨
      FirstDelivery cur programCore b c z j.status.id a.value rest ∨
      ∀ pre tail, rest = pre ++ tail →
        Buffered (run cur programCore b c z pre).pool j.status.id a.value) := by
  obtain ⟨source,_⟩ := Raw.Full.Goal.Carriers.Live.decided.mp ok
  obtain ⟨index,checked⟩ := sourceEntry source
  have now : x.pool.stop = .live := by
    apply Classical.byContradiction
    intro bad
    rw [stopped _ _ _ _ _ _ bad] at live
    contradiction
  obtain ⟨hand,wait⟩ := transfers checked seed before rest arrived now seen worker found done live
  exact ⟨index,(Raw.Full.Goal.Carriers.Live.coreRows ok).2,hand,wait.imp_right firstDelivery⟩

#print axioms windowsTransfer
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results
