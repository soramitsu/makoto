import SharedHeapExample

/-! The decoded function, not an extracted event count, determines the
    execution. The final ordinary return is checked by Full.perform and
    Full.finish. The ownership conclusion quantifies over the cursor,
    stock, original boxed payload owner and allocation oracle. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Example
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

private theorem unitResult {f : Func} (ok : signature f = true) : f.ret = .Unit := by
  simp only [signature,Bool.and_eq_true] at ok
  have h := ok.1.1.1.1.1.1.1.1.1.1.1
  split at h <;> try contradiction
  assumption

theorem certified {bs : List UInt8} {fid : Nat} (ok : verify bs fid = true) :
    ∃ p f code, decodeAll bs = some p ∧ p.fns[fid]? = some f ∧ f.body = some code ∧
      ∀ (oracle : Heap.Oracle) (next id owner : Nat) (rest : List Nat)
        (n : Int), Data.inRange .I64 n = true → (owner::id::rest).Nodup →
        let initial := start (boxed owner (number n .I64)) next (id::rest)
        let t := result oracle next id owner rest
        walk p f oracle initial code = some t ∧ Kept initial t ∧
        t.cells = [] ∧ t.data.next = next+1 ∧
        Full.perform f t.data.store (.Return none) =
          .ok {data := t.data.store,result := some unit} ∧
        Full.finish p f t.data.store unit = true := by
  simp only [verify,Option.any_eq_true,check,Bool.and_eq_true] at ok
  obtain ⟨p,bytes,f,index,sig,edge⟩ := ok
  cases body : f.body with
  | none => rw [body] at edge; contradiction
  | some code =>
    simp only [body,Option.bind_some] at edge
    split at edge <;> try contradiction
    rename_i i j path
    obtain ⟨newOp,cloneOp⟩ := Bool.and_eq_true_iff.mp edge
    refine ⟨p,f,code,bytes,index,body,?_⟩
    intro oracle next id owner rest n fits fresh
    have initial : Good (start (boxed owner (number n .I64)) next (id::rest)) := by
      refine ⟨?_,List.nodup_nil,?_⟩
      · simpa [start,State.books,Store.inventory,Store.ids,boxed,number,Value.owners,Kind.owns] using fresh
      · intro i h; contradiction
    have ran := outcomes sig path newOp cloneOp oracle next id owner rest n fits
    refine ⟨ran,walkKept initial ran,?_⟩
    simp only [Full.finish,unitResult sig,result]
    split <;> refine ⟨rfl,rfl,rfl,?_⟩ <;>
      simp [stop,Store.ids,Value.owners,Kind.owns,Value.live,Value.every,filled,Full.fits]

end Makoto.S1.Raw.Full.SharedHeap.Example
