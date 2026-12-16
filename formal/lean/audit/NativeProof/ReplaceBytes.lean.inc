import BucketLayout
import ReplaceC

/-!
Replay the two C descriptor assignments on a byte heap. The bucket
header supplies its pointer and live length. Fetch bytes from that
allocation and preserve every byte outside the overwritten field.
Descriptor contents are related to logical payloads by the caller.
-/
namespace NativeProof.ReplaceBytes
open ByteReserve (Block)
open GrowHeap (Heap put)
open GetAllocation (Bytes)
open SearchRead (Chain)
open BucketHeap (Holds Encoding)
open BucketLayout (Descriptor pair split_at join bound address install)

abbrev Raw := List UInt8

-- The setter saves the old descriptor. Its caller still has to return
-- that descriptor without replacing it with the incoming value.
def exchange (data incoming : Raw) (offset : Nat) : Option (Raw × Raw) := do
  let old := (data.drop offset).take 24
  let (written, saved) ← ReplaceC.swap ReplaceC.program old incoming
  let (_, reply) ← ReplaceC.eval ReplaceC.program.forward
    [(.localId 6, saved), (.localId 2, incoming)]
  return (data.take offset ++ written ++ data.drop (offset + 24), reply)

def run (h : Heap) (b : Block) (i : Nat) (incoming : Raw) : Option (Heap × Block × Raw) := do
  let q ← b.ptr
  let data ← h q
  let j := ReplaceC.position ReplaceC.program (b.len / 48) i
  let offset := j * 48 + 24
  guard (incoming.length = 24 ∧ offset + 24 ≤ b.len ∧ b.len ≤ data.length)
  let (result, reply) ← exchange data incoming offset
  return (put h q (some result), { b with bytes := result }, reply)

theorem field (front old tail incoming : Raw) (width : old.length = 24) :
    exchange (front ++ old ++ tail) incoming front.length =
      some (front ++ incoming ++ tail, old) := by
  have len : (front ++ old).length = front.length + 24 := by simp [width]
  rw [exchange, List.drop_left' len, List.append_assoc, List.drop_left, List.take_left' width,
    List.take_left, ReplaceC.transfer]
  rfl

theorem projected (xs : Chain) (i : Nat) (v : Bytes)
    (bound : xs.length ≤ WideReserve.slots 48) (valid : i < xs.length) :
    ReplaceC.start xs i v = some (xs.set i (xs[i].1, v), xs[i].2) := by
  rw [ReplaceC.control _ _ _ bound valid, SelectedCore.replace_eq]
  simp [List.modify_eq_set, List.getElem?_eq_getElem valid]

-- The prefix and suffix include every other live entry and all spare
-- storage. The key is shown separately to specify its exact position.
def Frame (h : Heap) (b : Block) (after : Heap) (last : Block) (i : Nat)
    (old incoming : Raw) : Prop :=
  last.ptr = b.ptr ∧ last.len = b.len ∧
  (∃ left key rest : Raw, left.length = i * 48 ∧ key.length = 24 ∧
    b.bytes = left ++ key ++ old ++ rest ∧ last.bytes = left ++ key ++ incoming ++ rest) ∧
  (∀ q, b.ptr ≠ some q → after q = h q)

theorem untouched {h after : Heap} {b last : Block} {i : Nat} {old incoming : Raw}
    (frame : Frame h b after last i old incoming)
    (saved : old.length = 24) (width : incoming.length = 24)
    (j : Nat) (other : j < i * 48 + 24 ∨ i * 48 + 48 ≤ j) :
    last.bytes[j]? = b.bytes[j]? := by
  obtain ⟨left, key, rest, start, size, source, result⟩ := frame.2.2.1
  rw [source, result]
  have first : (left ++ key).length = i * 48 + 24 := by rw [List.length_append, start, size]
  rcases other with before | beyond
  · have small : j < (left ++ key).length := first.symm ▸ before
    rw [List.append_assoc (left ++ key), List.append_assoc (left ++ key),
        List.getElem?_append_left small, List.getElem?_append_left small]
  · have extent : (left ++ key ++ old).length = i * 48 + 48 := by
      rw [List.length_append, first, saved, Nat.add_assoc]
    have same : (left ++ key ++ incoming).length = i * 48 + 48 := by
      rw [List.length_append, first, width, Nat.add_assoc]
    rw [List.getElem?_append_right (Nat.le_trans (Nat.le_of_eq same) beyond),
      List.getElem?_append_right (Nat.le_trans (Nat.le_of_eq extent) beyond), extent, same]

private theorem commit {repr : Descriptor} {h : Heap} {b : Block} {xs : Chain} {cap i q : Nat}
    (before : Holds (pair repr) h b xs cap) (hit : i < xs.length)
    (ptr : b.ptr = some q) (src : h q = some b.bytes) (front old rest incoming : Raw)
    (data : b.bytes = front ++ old ++ rest) (offset : front.length = i * 48 + 24)
    (saved : old.length = 24) (width : incoming.length = 24) :
    let bytes := front ++ incoming ++ rest
    run h b i incoming = some (put h q (some bytes), ⟨some q, b.len, bytes⟩, old) := by
  have n : b.len / 48 = xs.length := by rw [before.used, Nat.mul_div_cancel _ (by decide)]
  obtain ⟨pos, inBounds, _⟩ := ReplaceC.in_range _ _ (bound before) hit
  have room : i * 48 + 24 + 24 ≤ b.len := by rw [before.used]; omega
  have done : exchange b.bytes incoming (i * 48 + 24) =
      some (front ++ incoming ++ rest, old) := by
    rw [data, ← offset, field _ _ _ _ saved]
  simp [run, ptr, src, n, pos, width, room, before.valid.1, guard, done]

theorem replace (repr : Descriptor) (h : Heap) (b : Block) (xs : Chain) (cap i : Nat)
    (v : Bytes) (incoming : Raw) (encoded : repr v incoming) (width : incoming.length = 24)
    (before : Holds (pair repr) h b xs cap) (hit : i < xs.length) :
    ReplaceC.start xs i v = some (xs.set i (xs[i].1, v), xs[i].2) ∧
      ∃ after last old, run h b i incoming = some (after, last, old) ∧
        Holds (pair repr) after last (xs.set i (xs[i].1, v)) cap ∧
        old.length = 24 ∧ repr xs[i].2 old ∧ Frame h b after last i old incoming := by
  obtain ⟨left, part, right, spare, src, start, _, _, front, element, tail⟩ :=
    split_at before i hit
  obtain ⟨key, old, rfl, size, saved, keyEnc, valueEnc⟩ := element
  obtain ⟨q, ptr, owned⟩ := address before (Nat.lt_of_le_of_lt (Nat.zero_le _) hit)
  let bytes := left ++ key ++ incoming ++ (right ++ spare)
  let ys := xs.set i (xs[i].1, v)
  have source : b.bytes = left ++ key ++ old ++ (right ++ spare) := by
    rw [src]; simp only [List.append_assoc]
  have offset : (left ++ key).length = i * 48 + 24 := by rw [List.length_append, start, size]
  have ran := commit before hit ptr owned _ _ _ incoming source offset saved width
  refine ⟨projected xs i v (bound before) hit, put h q (some bytes), ⟨some q, b.len, bytes⟩,
    old, ran, ?_, saved, valueEnc, ptr.symm, rfl, ⟨left, key, right ++ spare, start, size,
    source, rfl⟩, ?_⟩
  · have equalSize : bytes.length = b.bytes.length := by
      rw [source]; simp only [bytes, List.length_append, width, saved]
    have new : pair repr (xs[i].1, v) (key ++ incoming) :=
      ⟨key, incoming, rfl, size, width, keyEnc, encoded⟩
    have full := join (Encoding.push front new (by simp [size, width])) tail
    have view : Encoding (pair repr) ys (left ++ (key ++ incoming) ++ right) := by
      rw [show ys = _ from List.set_eq_take_append_cons_drop, if_pos hit]
      simpa only [List.append_assoc, List.singleton_append] using full
    have layout : Encoding (pair repr) ys (bytes.take (ys.length * 48)) := by
      have eq : bytes = left ++ (key ++ incoming) ++ right ++ spare := by
        simp only [bytes, List.append_assoc]
      rw [eq, List.take_left' (BucketLayout.extent view)]
      exact view
    have final := install before ptr bytes equalSize layout
    rw [show ys.length * 48 = b.len by simp [ys, before.used]] at final
    exact final
  · intro j different
    have ne : j ≠ q := fun eq => different (eq.symm ▸ ptr)
    simp [put, ne]

-- The replay model rejects a malformed descriptor, a missing allocation
-- or an allocation shorter than the header claims. Behavior of the C
-- routine on invalid storage is outside this proof.
theorem malformed (h : Heap) (b : Block) (i : Nat) (incoming : Raw)
    (bad : incoming.length ≠ 24 ∨ b.ptr = none ∨
      ∀ q data, b.ptr = some q → h q = some data → data.length < b.len) :
    run h b i incoming = none := by
  cases ptr : b.ptr with
  | none => simp [run, ptr]
  | some q =>
    cases load : h q with
    | none => simp [run, ptr, load]
    | some data =>
      rcases bad with wrong | absent | short
      · simp [run, ptr, load, guard, wrong]
      · rw [ptr] at absent
        contradiction
      · have truncated := Nat.not_le.mpr (short _ _ ptr load)
        simp [run, ptr, load, guard, truncated]

-- On an occupied block the projected guard redirects an out-of-range
-- word index. This is precisely why replace needs the hit premise.
theorem redirected (h : Heap) (b : Block) (i : Nat) (incoming : Raw)
    (valid : b.valid) (pos : 0 < b.len / 48) (past : b.len / 48 ≤ i) (word : i < 2^64) :
    run h b i incoming = run h b (i % (b.len / 48)) incoming := by
  have select := ReplaceC.fallback _ _ pos past word
  have extent : b.len / 48 ≤ WideReserve.slots 48 :=
    Nat.div_le_div_right (Nat.le_trans valid.1 valid.2.1)
  have inRange := (ReplaceC.in_range _ _ extent (Nat.mod_lt i pos)).1
  simp only [run, select, inRange]

run_cmd do
  checkNativeProofAxioms ``field
  checkNativeProofAxioms ``projected
  checkNativeProofAxioms ``untouched
  checkNativeProofAxioms ``replace
  checkNativeProofAxioms ``malformed
  checkNativeProofAxioms ``redirected

end NativeProof.ReplaceBytes
