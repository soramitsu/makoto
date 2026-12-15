import PayloadBalance

/-!
Relate the exact previous descriptor in the log to the public reply
before the caller consumes it. Refused appends and ordinary misses
both lack a previous descriptor and differ in their error flags.
-/
namespace NativeProof.PayloadReply
open GrowHeap (Heap)
open TableArena (Blocks Covers)
open HistoryTable (TableState Sound TableRun keyOK contents needsSlot space)
open TableReplay (Input capture)
open TableHeap (Data)
open TableABI (Stored)
open SearchRead (find bucket first)

theorem reply {bank h : Heap} {bs : Blocks} {t : TableState} {x : Input} {d : Data} {r : TableRun}
    (sound : Sound t) (key : keyOK x.key) (before : Covers (BucketLayout.pair (Stored bank)) h bs t)
    (called : TableC.invoke t x.key x.value (decide (x.failAt = 1)) = some r) :
    let l := (PayloadPredict.next t (PayloadBalance.view bs) x d).2
    l.error = (capture r).error ∧ Option.Rel (Stored bank) (capture r).previous l.previous ∧
      ∀ raw, l.previous = some raw → raw ∈ l.caller := by
  rw [TableC.exact_result _ _ _ _ sound key] at called
  cases Option.some.inj called
  dsimp only [PayloadPredict.next, PayloadBalance.view, MutationExecution.prediction, contents]
  simp only [TableUpdates.view_eq _ sound.placed]
  cases pos : find (t.buckets (bucket x.key)) x.key with
  | some j =>
    obtain ⟨inside, _, previous, _⟩ := SearchRead.found _ _ _ pos
    obtain ⟨a, v, atIndex, _, valid⟩ := PayloadEdits.at_fields (before.stored _) inside
    simp only [previous]
    cases arg : x.value <;> simp [PayloadFlow.edit, arg, atIndex, needsSlot, space, capture, valid]
  | none =>
    have absent : first (t.buckets (bucket x.key)) x.key = none := by
      simpa [first] using (SearchRead.miss _ _).mp pos
    simp only [absent]
    cases arg : x.value with
    | none => simp [PayloadFlow.edit, arg, needsSlot, space, capture]
    | some v =>
      cases ok : (space (t.buckets (bucket x.key)).length (t.capacity (bucket x.key)) true
          (decide (x.failAt = 1))).ok <;> simp [PayloadFlow.edit, arg, needsSlot, capture, ok]

run_cmd checkNativeProofAxioms ``reply

end NativeProof.PayloadReply
