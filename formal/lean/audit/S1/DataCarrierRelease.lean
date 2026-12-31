import DataCarrierModels
import HostTypedProgramRelease

/-! Reconstruct the original entry and the proof on all public and
    internal rows from paired releases. Each sequence can vary independently. -/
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

local notation "source" => program bs depth budget n = some (p,t,ids,fid,r)
local notation "pairedFiles" => checkedRelease bs xf xs yf ys prelude depth budget slice n =
  some (p,t,ids,x,y,fid,r)

theorem allGoals (ok : source) (s : Method) :
    Unresolved s p t ↔ Generated.AllGoals p t :=
  exactly.trans (completeIff (programIff.mp ok).2.1)

theorem originalProgram (ok : source) (s : Method) (rest : Unresolved s p t) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some fid ∧
      (∃ m, Follows p m) ∧ Complete p t ∧ Independent p t ∧
      WindowsMeaning.Bounded.Exact p r t ∧ FramesCorrect bs p ids fid := by
  obtain ⟨unique,entry,_,model,independent,finish⟩ := programSource ok
  exact ⟨unique,entry,model,exactly.mp rest,independent,finish ((allGoals ok s).mp rest)⟩

theorem paired (ok : pairedFiles) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some fid ∧
      (∃ m, Follows p m) ∧ Complete p t ∧ Independent p t ∧
      WindowsMeaning.Bounded.Exact p r t ∧ FramesCorrect bs p ids fid := by
  obtain ⟨entry,goals,independent,exactProof,frames⟩ := checkedSource ok
  obtain ⟨unique,index,_,model,_⟩ := programSource entry
  have done := (completeIff (programIff.mp entry).2.1).mpr goals
  exact ⟨unique,index,model,done,independent,exactProof,frames⟩

theorem pairedLists (ok : pairedFiles) {g : Obligation} (row : Claim.obligation g ∈ rows t)
    {m : Meaning} (law : Follows p m) {ρ : Valuation} (fit : Admits p g.binders ρ)
    {f : Name → List Image} (typed : Types p g.binders f)
    (hs : ∀ a ∈ g.hyps, @Term.holds m p a (replaceLists ρ f)) :
    @Term.holds m p g.claim (replaceLists ρ f) :=
  allLists (paired ok).2.2.2.1 row law fit typed hs

#print axioms allGoals
#print axioms originalProgram
#print axioms paired
#print axioms pairedLists
end Makoto.S1.Raw.Full.Goal.Carriers.Live
