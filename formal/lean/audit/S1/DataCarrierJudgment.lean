import DataCarrierWindows

/-! Separate regeneration and semantic validity from the choice of solver.
    The validity premise includes the internal laws and list-valued binders. -/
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

open Erased.Interleaved.Table.Compound.Recursive
open Coverage.Transcript Passage.Frontier.ListenerSteps.Balance

open Specifications.Demands.Typed

def Established (bs : Bytes) (p : Schema.Program) (t : Packet)
    (ids : List Nat) (fid : Nat) (r : WindowsMeaning.Table) :=
  program bs 2 108 64 = some (p,t,ids,fid,r) ∧
  Evaluations.calls p r ids = true ∧ (Roots.check bs ids).isSome = true ∧ Complete p t

theorem established (ok : windows bs = some (p,t,ids,fid,r)) :
    Established bs p t ids fid r := by
  obtain ⟨read,calls,roots,_⟩ := decided.mp ok
  exact ⟨read,calls,roots,(coreRows ok).1⟩

namespace Established

local notation "validCore" => Established bs p t ids fid r

theorem coreRows (ok : validCore) : Complete p t ∧ Generated.AllGoals p t :=
  ⟨ok.2.2.2,publicGoals ok.2.2.2⟩

theorem package (ok : validCore) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some fid ∧
    ServiceRows.generate p = some t ∧ (∃ m, Follows p m) ∧
    Complete p t ∧ Control p fid ∧ ReturnedLengths p ∧ Evaluations.Domain p r ∧
    Specifications.Demands.Typed.Roots.check bs ids = some (p,r) ∧ Single.Recursive p r ∧
    FramesCorrect bs p ids fid ∧ Enforced bs p t ids fid r ∧ WindowsPair.Returns p r ∧
    Evaluations.Truth p r := by
  obtain ⟨read,calls,roots,done⟩ := ok
  have all := publicGoals done
  obtain ⟨same,entry,made,model,control,lengths,domain,correct⟩ := Evaluations.source read calls
  obtain ⟨hit,recur⟩ := Single.recursion read calls roots
  obtain ⟨_,_,_,_,_,finish⟩ := programSource read
  exact ⟨same,entry,made,model,done,control,lengths,domain,hit,recur,(finish all).2,correct all⟩

theorem inhabited (ok : validCore) {c : Claim} (mem : c ∈ rows t) :
    Supplied p (variables c) ∧ ∀ m, Follows p m → TrueFor m p c := by
  have read := ok.1
  obtain ⟨_,_,_,_,given,_⟩ := framedSource (programIff.mp read).1
  exact ⟨given _ mem,fun m laws => (coreRows ok).1 m laws c mem⟩

#print axioms coreRows
#print axioms package
#print axioms inhabited
end Established

#print axioms established
end Makoto.S1.Raw.Full.Goal.Carriers.Live
