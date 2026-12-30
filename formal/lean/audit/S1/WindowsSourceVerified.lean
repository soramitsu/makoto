import WindowsSourceSound
import WindowsSourceCheck

/-! A successful byte-only run proves the same implication as any
    independent derivation of the regenerated public propositions. -/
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

theorem verified {s : Method} (ok : verifyWith s bs = some (p,t,ids,fid,r)) :
    Coverage.Transcript.ServiceRows.generate p = some t ∧ AllGoals p t ∧ Correct bs p := by
  obtain ⟨read,claims⟩ := discharges ok
  have generated := (programSource (translation.mp read).1).2.2.1
  exact ⟨generated,claims,sound read claims⟩

theorem fromBytes (ok : verify bs = some (p,t,ids,fid,r)) :
    Correct bs p ∧ (∀ q, Raw.Represents bs q ↔ q = p) ∧
    (∀ c ∈ rows t, Supplied p (variables c) ∧ ∀ m, Follows p m → TrueFor m p c) := by
  obtain ⟨_,_,correct⟩ := verified ok
  obtain ⟨accepted,_⟩ := AllPosts.checked.mp (previous ok)
  exact ⟨correct,correct.2.1,fun _ mem => inhabited accepted mem⟩

#print axioms verified
#print axioms fromBytes
end Makoto.S1.WindowsSource
