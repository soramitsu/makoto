import DataCarrierDecision
import DataArithmeticMethod

/-! The concrete Windows check has one input. Every generated context is
    inhabited. Even a sequence binder cannot hide a false proposition. -/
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

def windows (bs : Bytes) := decideProgram (Arithmetic.method 6 3) bs 2 108 64

local notation "checkedCore" => windows bs = some (p,t,ids,fid,r)

theorem package (ok : checkedCore) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some fid ∧
    ServiceRows.generate p = some t ∧ (∃ m, Follows p m) ∧
    Complete p t ∧ Control p fid ∧ ReturnedLengths p ∧ Evaluations.Domain p r ∧
    Specifications.Demands.Typed.Roots.check bs ids = some (p,r) ∧ Single.Recursive p r ∧
    FramesCorrect bs p ids fid ∧ Enforced bs p t ids fid r ∧ WindowsPair.Returns p r ∧
    Evaluations.Truth p r :=
  coreContracts ok

theorem inhabited (ok : checkedCore) {c : Claim} (mem : c ∈ rows t) :
    Supplied p (variables c) ∧ ∀ m, Follows p m → TrueFor m p c := by
  obtain ⟨read,_,_,_⟩ := decided.mp ok
  obtain ⟨_,_,_,_,given,_⟩ := framedSource (programIff.mp read).1
  exact ⟨given _ mem,fun m laws => (coreRows ok).1 m laws c mem⟩

theorem noFalseRow (ok : checkedCore) (vs : List Var) :
    Claim.obligation (refutation vs) ∉ rows t := by
  intro mem
  obtain ⟨_,_,_,⟨m,law⟩,_⟩ := package ok
  obtain ⟨supply,proof⟩ := inhabited ok mem
  exact rejectFalse supply m (proof m law)

theorem windowsLists (ok : checkedCore) {g : Obligation} (row : Claim.obligation g ∈ rows t)
    {m : Meaning} (law : Follows p m) {ρ : Valuation} (fit : Admits p g.binders ρ)
    {f : Name → List Image} (typed : Types p g.binders f)
    (hs : ∀ a ∈ g.hyps, @Term.holds m p a (replaceLists ρ f)) :
    @Term.holds m p g.claim (replaceLists ρ f) :=
  allLists (coreRows ok).1 row law fit typed hs

#print axioms package
#print axioms inhabited
#print axioms noFalseRow
#print axioms windowsLists
end Makoto.S1.Raw.Full.Goal.Carriers.Live
