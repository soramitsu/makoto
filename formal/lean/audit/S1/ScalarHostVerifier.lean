import ScalarHostReceipt

/-! The direct verification protocol can obtain its arithmetic
    answers from the host. It needs a successful Rust observation
    only for pairs in this exact certificate's regenerated list. -/

namespace Makoto.S1.ScalarHost
open NativeProof RuntimeRefinement RuntimeTrace RuntimeMachine HostMatrixSource
open EvidenceReplay DirectAffineGoal
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {calls : Calls} {read : Bytes → Option Cert} {expected : Expected}
    {bytes : Bytes} {prepared : Prepared} {c : Cert}
    {ms : List EvidenceReplay.Matrix} {ws : List Weights}

theorem gathered (len : ms.length = ws.length)
    (seen : ∀ m w, (m,w) ∈ ms.zip ws → Host calls m w (.ok true)) :
    Batch calls ms ws := by
  induction ms generalizing ws with
  | nil =>
    cases ws with
    | nil => exact .nil
    | cons => contradiction
  | cons m ms ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      refine .cons (seen m w (by simp)) (ih (Nat.succ.inj len) ?_)
      intro b v member
      exact seen b v (List.mem_cons_of_mem _ member)

theorem regenerated (ok : regen direct prepared c = some ms) :
    c.translation = .direct ∧ c.cuts = [] ∧ c.steps = [] ∧ c.parts = [] ∧
    ∃ w rows, prepared = some (w,rows) ∧ MixedReceipt.pack w rows = some ms := by
  cases route : EvidenceSource.kind c.translation <;>
    simp only [regen,route,direct,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  case tree => obtain ⟨_,_,_,_,_,_,bad⟩ := ok; cases bad
  case pruned => obtain ⟨_,_,_,_,_,_,bad⟩ := ok; cases bad
  case components => obtain ⟨_,_,_,_,_,bad,_⟩ := ok; cases bad
  case leaf =>
    obtain ⟨_,cuts,_,steps,_,parts,_,sel,⟨w,rows⟩,source,pack⟩ := ok
    simp [guard] at cuts steps parts sel
    exact ⟨sel,cuts,steps,parts,w,rows,source,pack⟩

/-- A local table of callback answers suffices. Nothing is required
    about unrelated inputs, rejections or later executions. -/
def Verified (calls : Calls) (read : Bytes → Option Cert) (expected : Expected)
    (bytes : Bytes) (prepared : Prepared) : Prop :=
  ∃ answer : EvidenceReplay.Matrix → Weights → Bool,
    accept read EvidenceWire.canonical direct answer expected prepared bytes = some () ∧
    ∀ c ms m w, read bytes = some c → regen direct prepared c = some ms →
      (m,w) ∈ ms.zip c.weights → answer m w = true → Host calls m w (.ok true)

theorem received (h : Verified calls read expected bytes prepared) :
    Received calls read expected bytes prepared := by
  obtain ⟨answer,ok,seen⟩ := h
  obtain ⟨cert,ms,receipt⟩ := EvidenceReplay.accepted _ _ _ _ _ _ _ ok
  obtain ⟨selector,cuts,steps,parts,w,rows,ready,packed⟩ := regenerated receipt.regenerated
  refine ⟨cert,w,rows,ms,receipt.decoded,receipt.identity,receipt.canonical,
    selector,cuts,steps,parts,ready,packed,receipt.nonempty,gathered receipt.count ?_⟩
  intro m w member
  exact seen cert ms m w receipt.decoded receipt.regenerated member (receipt.every m w member)

theorem verified (src : Source calls) (ok : Verified calls read expected bytes prepared) :
    ∃ needed, ∀ fuel, needed ≤ fuel →
      MixedReceipt.replayPrepared prepared src.kernel fuel read expected bytes = some () :=
  transport src (received ok)

theorem noEmpty (calls : Calls) (ws : Weights) : ¬Host calls [] ws (.ok true) := by
  simp [Host,build]

theorem noZeroColumns (calls : Calls) (ws : Weights) : ¬Host calls [[]] ws (.ok true) := by
  simp [Host,build]

theorem noRagged (calls : Calls) (ws : Weights) : ¬Host calls [[1],[1,2]] ws (.ok true) := by
  simp [Host,build]

theorem noMissingWeights (calls : Calls) : ¬Host calls [[1],[2]] [1] (.ok true) := by
  simp [Host,build]

theorem noEmptyReceipt (decoded : read bytes = some c) (empty : c.weights = []) :
    ¬ Verified calls read expected bytes prepared := by
  intro ok
  obtain ⟨cert,_,_,ms,found,_,_,_,_,_,_,_,_,nonempty,h⟩ := received ok
  cases Option.some.inj (decoded.symm.trans found)
  have len := aligned h
  simp [empty] at len
  exact nonempty len

run_cmd do
  checkNativeProofAxioms ``verified
  checkNativeProofAxioms ``noEmptyReceipt

end Makoto.S1.ScalarHost
