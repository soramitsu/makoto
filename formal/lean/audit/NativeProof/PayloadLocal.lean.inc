import PayloadFlow

/-!
Connect the descriptor edits and ownership log to the byte operation
reached by search. A hit returns the exact old value descriptor. On
removal the first field of the saved pair is dropped by the callee.
-/
namespace NativeProof.PayloadLocal
open ByteReserve (Block)
open GetAllocation (Bytes)
open GrowHeap (Heap)
open SearchRead (Chain find)
open BucketHeap (Holds)
open BucketLayout (pair)
open PayloadC (Raw)
open PayloadEdits (Pair entries)
open PayloadFlow (edit)
open TableABI (Stored Supplied)
open TableHeap (Data)
open TableReplay (Input)

variable {bank h after : Heap} {b last : Block} {xs : Chain} {cap i : Nat}
  {x : Input} {d : Data} {a : Option Nat} {old : Raw}

private theorem selected (before : Holds (pair (Stored bank)) h b xs cap)
    (inside : i < xs.length) {left right : List Pair} {e : Pair}
    (src : entries b = left ++ [e] ++ right) (offset : left.length = i) :
    Stored bank xs[i].1 e.1 ∧ Stored bank xs[i].2 e.2 := by
  obtain ⟨k, v, atIndex, key, value⟩ := PayloadEdits.at_fields before inside
  have hit : (entries b)[i]? = some e := by
    rw [src, List.append_assoc, ← offset, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  rw [← Option.some.inj (atIndex.symm.trans hit)]
  exact ⟨key, value⟩

theorem replace_hit (before : Holds (pair (Stored bank)) h b xs cap)
    (data : Supplied bank x d) {v : Bytes} (insert : x.value = some v)
    (inside : i < xs.length) (ok : Bool)
    (ran : ReplaceBytes.run h b i d.value = some (after, last, old)) :
    let result := edit x d (entries b) (some i) ok
    entries last = result.1 ∧ result.2.previous = some old ∧ result.2.inside = [d.key] ∧
      result.2.caller = [old] ∧ Stored bank xs[i].2 old := by
  rw [Supplied, insert] at data
  obtain ⟨left, e, right, src, offset, saved, dst⟩ :=
    PayloadEdits.replace before inside data.2 (TableABI.decodes data.2).2 ran
  have value := (selected before inside src offset).2
  have action := PayloadFlow.hit x d left e right ok
  rw [insert, offset, ← src] at action
  dsimp only
  rw [action, saved]
  exact ⟨dst, rfl, rfl, rfl, value⟩

theorem erase_hit (before : Holds (pair (Stored bank)) h b xs cap) (remove : x.value = none)
    (inside : i < xs.length) (d : Data) (ok : Bool)
    (ran : EraseBytes.run h b i = some (after, last, old)) :
    let result := edit x d (entries b) (some i) ok
    entries last = result.1 ∧ result.2.previous = some (old.drop 24) ∧
      result.2.inside = [old.take 24] ∧ result.2.caller = [d.key, old.drop 24] ∧
      Stored bank xs[i].1 (old.take 24) ∧ Stored bank xs[i].2 (old.drop 24) := by
  obtain ⟨left, e, right, src, offset, saved, dst⟩ := PayloadEdits.erase before inside ran
  obtain ⟨key, value⟩ := selected before inside src offset
  have width := (TableABI.decodes key).2
  have action := PayloadFlow.hit x d left e right ok
  rw [remove, offset, ← src] at action
  dsimp only
  rw [action, saved, List.take_left' width, List.drop_left' width]
  exact ⟨dst, rfl, rfl, rfl, key, value⟩

theorem local_edit (before : Holds (pair (Stored bank)) h b xs cap) (data : Supplied bank x d)
    (fresh : ∀ q, a = some q → h q = none)
    (located : SearchC.locate xs x.key = some (find xs x.key))
    (ran : TableHeap.write h b xs cap x.key x.value d a = some (after, last)) :
    entries last = (edit x d (entries b) (find xs x.key) (GrowC.requested xs.length cap 1 b.ptr a).ok).1 := by
  simp only [TableHeap.write, located, Option.bind_eq_bind, Option.bind_some] at ran
  cases pos : find xs x.key with
  | some i =>
    obtain ⟨inside, _⟩ := SearchRead.found _ _ _ pos
    cases arg : x.value with
    | none =>
      simp only [pos, arg, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
      obtain ⟨⟨mid, next, saved⟩, wrote, eq⟩ := ran
      cases eq
      exact (erase_hit before arg inside d _ wrote).1
    | some v =>
      simp only [pos, arg, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
      obtain ⟨⟨mid, next, saved⟩, wrote, eq⟩ := ran
      cases eq
      exact (replace_hit before data arg inside _ wrote).1
  | none =>
    cases arg : x.value with
    | none =>
      simp only [pos, arg, Option.pure_def, Option.some.injEq] at ran
      cases ran
      simp [edit, arg]
    | some v =>
      rw [Supplied, arg] at data
      have kw := (TableABI.decodes data.1).2
      have vw := (TableABI.decodes data.2).2
      simp only [pos, arg] at ran
      cases ok : (GrowC.requested xs.length cap 1 b.ptr a).ok with
      | true =>
        simpa [edit, arg] using PayloadEdits.append before d kw vw fresh ok ran
      | false =>
        have fit : pair (Stored bank) (x.key, v) (d.key ++ d.value) :=
          ⟨d.key, d.value, rfl, kw, vw, data⟩
        obtain ⟨_, _, _, done, _, _, rollback, _⟩ :=
          BucketHeap.append _ _ _ _ _ _ _ fit (by simp [kw, vw]) before a fresh
        rw [ran, Option.some.injEq, Prod.mk.injEq] at done
        have unchanged := done.2.trans (rollback ok).2
        simp [edit, arg, unchanged]

run_cmd do
  checkNativeProofAxioms ``replace_hit
  checkNativeProofAxioms ``erase_hit
  checkNativeProofAxioms ``local_edit

end NativeProof.PayloadLocal
