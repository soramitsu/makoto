import PayloadObserved

/-!
The destructor visits the entries of one bucket, then frees its
allocation before moving to the next bucket. Replay that one trace
in order. At a bucket release check both liveness and allocation size.
At a field event check the key and then the value in the payload heap.
-/
namespace NativeProof.PayloadInterleave
open DropC (Event visit walk program)
open GrowHeap (Heap)
open PayloadCleanup (nested close)
open PayloadRead (inventory)
open PayloadCall (State)
open ByteReserve (Block)

def free (h : Heap) (q size : Nat) : Option Heap := do
  let data ← h q
  guard (data.length = size)
  return fun j => if j = q then none else h j

def run (h pool : Heap) : List Event → Option (Heap × Heap)
  | [] => some (h, pool)
  | .fields k v :: tail => do
    let p ← PayloadC.drop_key pool k
    let next ← PayloadC.drop p v
    run h next tail
  | .free q size :: tail => do
    let next ← free h q size
    run next pool tail

private def buckets (h : Heap) : List Event → Option Heap
  | [] => some h
  | .fields _ _ :: tail => buckets h tail
  | .free q size :: tail => (free h q size).bind (fun next => buckets next tail)

private theorem append (h : Heap) (xs ys : List Event) :
    buckets h (xs ++ ys) = (buckets h xs).bind (fun next => buckets next ys) := by
  induction xs generalizing h with
  | nil => rfl
  | cons e es ih => cases e <;> simp [buckets, ih, Option.bind_assoc]

private theorem skip (h : Heap) (raw : DropC.Raw) (ids : List Nat) :
    buckets h (ids.map (DropC.entry false raw)) = some h := by
  induction ids with
  | nil => rfl
  | cons i is ih => exact ih

private theorem visit_ok {h next : Heap} {b : Block} {log : List Event}
    (done : visit program h b = some (next, log)) :
    buckets h log = some next := by
  by_cases blank : b.len = 0 ∧ b.bytes.length = 0
  · simp [visit, program, blank.1, blank.2] at done
    obtain ⟨rfl, rfl⟩ := done
    rfl
  · have test : ¬(b.len = 0 ∧ decide (b.bytes.length ≠ 0) = false) := by simpa using blank
    simp only [visit, program, Bool.false_eq_true, ↓reduceIte, test,
      Option.bind_eq_bind, Option.bind_eq_some_iff] at done
    obtain ⟨_, _, q, _, raw, data, _, checked, eq⟩ := done
    have size : raw.length = b.bytes.length := by
      by_cases fits : b.len ≤ raw.length ∧ raw.length = b.bytes.length
      · exact fits.2
      · simp [guard, fits] at checked
    by_cases empty : b.bytes = []
    · simp [empty] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact skip ..
    · simp [empty] at eq
      obtain ⟨rfl, rfl⟩ := eq
      rw [append, skip]
      simp [buckets, free, data, size, guard]

private theorem walk_ok {bs : DropC.Blocks} {h after : Heap} {trace : List Event} {ids : List (Fin 4)}
    (done : walk program bs h ids = some (after, trace)) :
    buckets h trace = some after := by
  induction ids generalizing h trace with
  | nil =>
    simp [walk] at done
    obtain ⟨rfl, rfl⟩ := done
    rfl
  | cons i is ih =>
    simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at done
    obtain ⟨⟨mid, log⟩, first, ⟨last, rest⟩, tail, rfl, rfl⟩ := done
    rw [append, visit_ok first, Option.bind_some, ih tail]

private theorem combine {h pool after final : Heap} {trace : List Event}
    (hs : buckets h trace = some after) (ps : nested pool trace = some final) :
    run h pool trace = some (after, final) := by
  induction trace generalizing h pool with
  | nil =>
    simp [buckets] at hs
    simp [nested] at ps
    rw [← hs, ← ps]
    rfl
  | cons e es ih =>
    cases e with
    | fields k v =>
      simp only [nested, Option.bind_eq_bind, Option.bind_eq_some_iff] at ps
      obtain ⟨p, first, q, second, tail⟩ := ps
      simp [run, first, second, ih (h := h) hs tail]
    | free q size =>
      rw [buckets, Option.bind_eq_some_iff] at hs
      obtain ⟨mid, freeIt, tail⟩ := hs
      simp [run, freeIt, ih (pool := pool) tail ps]

theorem ordered {s : State} {h pool : Heap} {ds : List PayloadC.Raw}
    (closed : close s = some (h, pool, ds)) :
    ∃ trace, DropC.run program s.blocks s.buckets = some (h, trace) ∧
      trace.flatMap PayloadRead.release = ds ∧
      run s.buckets s.pool trace = some (h, pool) := by
  simp only [close, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at closed
  obtain ⟨⟨last, trace⟩, seen, final, consumed, rfl, rfl, rfl⟩ := closed
  exact ⟨trace, seen, rfl, combine (walk_ok seen) consumed⟩

-- At each of the 36 stopping points, replay one mixed trace. Its
-- payload subsequence is the one captured at this stopping point.
theorem every (k : Nat) (h : k ≤ TableReplay.inputs.length) :
    ∃ mid pre rs trace,
      PayloadHistory.run PayloadFixture.supply 0
        (PayloadCleanup.start PayloadObserved.empty PayloadFixture.bank)
        (TableReplay.inputs.take k) = some (mid, pre, PayloadHistory.replies rs) ∧
      TableReplay.replay HistoryTable.initial (TableReplay.inputs.take k) = some rs ∧
      DropC.run program mid.blocks mid.buckets = some (PayloadObserved.empty, trace) ∧
      run mid.buckets mid.pool trace =
        some (PayloadObserved.empty, PayloadCleanup.cleared PayloadFixture.bank
          (PayloadInput.pending PayloadFixture.supply 0 (TableReplay.inputs.take k))) ∧
      PayloadReplay.recorded.payload_cleanup[k]? =
        some (PayloadPool.names (trace.flatMap PayloadRead.release)) := by
  obtain ⟨mid, pre, rs, part, replay, closed, log, _⟩ := PayloadObserved.every k h
  obtain ⟨trace, done, same, checked⟩ := ordered closed
  exact ⟨mid, pre, rs, trace, part, replay, done, checked, by rw [same, log]⟩

-- The same number can identify different allocations in the two
-- namespaces. Neither a payload nor a bucket can be released twice.
private def block : Heap := fun p => if p = 1 then some [97] else none
private def pair := Event.fields (TableABI.pack 1 1 1) (TableABI.pack 0 0 0)

theorem faults :
    (run block block [pair, .free 1 1]).isSome = true ∧
    (run block block [pair, .free 1 2]).isSome = false ∧
    (run block block [pair, .free 1 1, pair]).isSome = false ∧
    (run block block [pair, .free 1 1, .free 1 1]).isSome = false := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``ordered
  checkNativeProofAxioms ``every
  checkNativeProofAxioms ``faults

end NativeProof.PayloadInterleave
