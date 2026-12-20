import LocalCAppendCall
import LocalCGrant

/-!
The new bucket uses the slot after the last nonempty input. The two
descriptor arguments, their payloads and every occupied registry slot
survive the grant. A zero-length argument needs no occupied slot.
-/
namespace NativeProof.LocalCGrant
open LocalCFrame (Visible Memory Byte)
open LocalCPrepare (Same Object used count address heap block event Untouched)
open LocalCAppend (Call)

attribute [local irreducible] LocalCImages.scalar LocalCDecision.data

variable {v : Visible} {m u : Memory} {a i n r : Nat} {key val bs : List Byte}

theorem retained (success : Success v m u n) (limit : n ≤ 2)
    (loc : a = 24 ∨ a = 7008) (live : bs ≠ [] → i < n)
    (obj : Object v m i a bs) : Object v u i a bs := by
  have header : Same m u a 24 := by
    intro j hj
    apply success.frame
    · unfold Untouched block event
      omega
    all_goals omega
  have payload : LocalCHash.Same m u (address i bs) bs.length := by
    intro j hj
    have pos : bs ≠ [] := by intro nil; simp [nil] at hj
    have hi := obj.limit
    have idx := live pos
    rw [address,if_neg pos]
    apply success.frame <;> simp only [heap,Untouched,block,event] <;> omega
  have eq := LocalCEntry.sameFields header
  refine ⟨header.live obj.live,eq.trans obj.fields,payload.readable obj.bytes,
    ?_,obj.limit,fun pos => (obj.reg pos).keep ?_⟩
  · refine Eq.trans ?_ obj.value
    unfold LocalCDecision.data
    rw [eq,obj.fields,payload.image]
  · intro j hj
    have idx := live pos
    apply success.frame <;> simp only [Untouched,block,event] <;> omega

theorem kept (call : Call v m key val r) (success : Success v m u (count key val)) :
    Object v u 0 24 key ∧ Object v u (used 0 key) 7008 val := by
  have bound := call.args.bound
  refine ⟨retained success bound (by decide) ?_ call.args.left,
    retained success bound (by decide) ?_ call.args.right⟩
  · intro nonempty
    unfold count used
    rw [if_neg nonempty]
    split <;> decide
  · intro nonempty
    change used 0 key < if val = [] then used 0 key else used 0 key + 1
    rw [if_neg nonempty]
    omega

run_cmd do
  checkNativeProofAxioms ``retained
  checkNativeProofAxioms ``kept

end NativeProof.LocalCGrant
