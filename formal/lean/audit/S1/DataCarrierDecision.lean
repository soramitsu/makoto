import DataCarrierRoutes
import HostTypedSingleRecursive

/-! Check the input bytes without supplying a transcript or external witnesses.
    The same packet feeds the logical and operational conclusions. -/
namespace Makoto.S1.Raw.Full.Goal.Carriers.Live
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Coverage.Transcript.Startup
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Passage.Frontier.ListenerSteps.Balance.WindowsPair
open WindowsMeaning
open NativeProof EvidenceReplay Generated

variable {bs xf yf prelude : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat}
    {x y : Ofuda.Files.Ledger} {r : WindowsMeaning.Table}

open Coverage.Transcript Passage.Frontier.ListenerSteps.Balance
open Specifications.Demands.Typed

def decideProgram (s : Method) (bs : Bytes) (depth budget n : Nat) :
    Option (Schema.Program × Packet × List Nat × Nat × WindowsMeaning.Table) := do
  let (p,t,ids,fid,r) ← program bs depth budget n
  guard (Evaluations.calls p r ids && (Roots.check bs ids).isSome && clears s bs p t)
  return (p,t,ids,fid,r)

variable {s : Method}
local notation "acceptedCore" => decideProgram s bs depth budget n = some (p,t,ids,fid,r)

theorem decided : acceptedCore ↔
    program bs depth budget n = some (p,t,ids,fid,r) ∧
    Evaluations.calls p r ids = true ∧ (Roots.check bs ids).isSome = true ∧
    clears s bs p t = true := by
  simp only [decideProgram,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true]
  constructor
  · rintro ⟨_,_,_,_,_,read,_,⟨⟨calls,roots⟩,ok⟩,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨read,calls,roots,ok⟩
  rintro ⟨read,calls,roots,ok⟩
  exact ⟨_,_,_,_,_,read,(),⟨⟨calls,roots⟩,ok⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem coreRows (ok : acceptedCore) : Complete p t ∧ Generated.AllGoals p t := by
  obtain ⟨read,_,_,proof⟩ := decided.mp ok
  have done := provedFromCore read proof
  exact ⟨done,publicGoals done⟩

theorem coreContracts (ok : acceptedCore) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some fid ∧
    ServiceRows.generate p = some t ∧ (∃ m, Follows p m) ∧
    Complete p t ∧ Control p fid ∧ ReturnedLengths p ∧ Evaluations.Domain p r ∧
    Roots.check bs ids = some (p,r) ∧ Single.Recursive p r ∧
    FramesCorrect bs p ids fid ∧ Enforced bs p t ids fid r ∧ WindowsPair.Returns p r ∧ Evaluations.Truth p r := by
  obtain ⟨read,calls,roots,_⟩ := decided.mp ok
  obtain ⟨done,all⟩ := coreRows ok
  obtain ⟨same,entry,made,model,control,lengths,domain,correct⟩ := Evaluations.source read calls
  obtain ⟨hit,recur⟩ := Single.recursion read calls roots
  obtain ⟨_,_,_,_,_,finish⟩ := programSource read
  exact ⟨same,entry,made,model,done,control,lengths,domain,hit,recur,(finish all).2,correct all⟩

#print axioms decided
#print axioms coreRows
#print axioms coreContracts
end Makoto.S1.Raw.Full.Goal.Carriers.Live
