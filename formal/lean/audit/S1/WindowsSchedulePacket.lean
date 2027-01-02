import WindowsScheduleCombined
import DataCarrierWindows

/-! Compare the independently decoded program and entry of the
    Windows proof packet with the schedule explorer. Use the raw
    explorer for this comparison. A typed yielding invocation
    requires nonempty postconditions, which are outside the
    projected task rule used by the current packet generator. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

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
open Coverage.Transcript

variable {bs : List UInt8} {depth entry : Nat} {p : Schema.Program} {b : Raw.Budget}
    {V : Type} [DecidableEq V] {c : Codes V} {fuel : Nat} {data : Explore.Tapes V}
    {leaves : List (Explore.Leaf Raw.Window V)}
    {t : Packet} {ids : List Nat} {table : WindowsMeaning.Table}

theorem windowsPacket
    (packet : Carriers.Live.windows bs = some (p,t,ids,entry,table))
    (ok : Explore.verify bs depth b c fuel data = some leaves) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some entry ∧
    ServiceRows.generate p = some t ∧ (∃ m, Follows p m) ∧ Generated.AllGoals p t ∧
    Registry.check bs depth entry = some p ∧
    Explore.Covers p entry b c fuel data leaves := by
  obtain ⟨source,root,made,model,_⟩ := Carriers.Live.package packet
  obtain ⟨q,i,unique,index,scan,cover⟩ := Explore.universal ok
  have same := (source q).mp ((unique q).mpr rfl)
  subst q
  cases Option.some.inj (index.symm.trans root)
  exact ⟨source,root,made,model,(Carriers.Live.coreRows packet).2,scan,cover⟩

#print axioms windowsPacket
end Makoto.S1.Cooperative.Network.Typed.Fork
