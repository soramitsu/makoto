import GrowHeap
import AppendC

/-!
Connect growth and the following entry write to a byte heap. The caller
supplies the representation relation for a 48-byte descriptor pair.
Two occurrences of the same payload may have different addresses.
-/
namespace NativeProof.BucketHeap
open ByteReserve (Block Word)
open GrowHeap (Heap owns live put)
open GrowC (Receipt requested)
open SearchRead (Chain)
open AppendCore (Entry)
open HistoryTable (space)

abbrev Layout := Entry → List UInt8 → Prop

inductive Encoding (fits : Layout) : Chain → List UInt8 → Prop
  | empty : Encoding fits [] []
  | push {xs data e part} : Encoding fits xs data → fits e part → part.length = 48 →
      Encoding fits (xs ++ [e]) (data ++ part)

structure Holds (fits : Layout) (h : Heap) (b : Block) (xs : Chain) (cap : Nat) : Prop where
  valid : b.valid
  owned : owns h b
  extent : b.bytes.length = cap * 48
  used : b.len = xs.length * 48
  contents : Encoding fits xs (b.bytes.take b.len)

-- Keep bytes past the destination slot unchanged. The caller supplies
-- the next index, so a mismatched length would change the outcome.
def write (part : List UInt8) (h : Heap) (b : Block) (index : Nat)
    (r : Receipt) : Option (Heap × Block) := do
  let after ← GrowHeap.replay h r.events
  if !r.ok then return (after, b)
  let q ← r.ptr
  let raw ← after q
  let offset := index * 48
  if offset + 48 ≤ raw.length then
    let data := raw.take offset ++ part ++ raw.drop (offset + 48)
    return (put after q (some data), ⟨some q, offset + 48, data⟩)
  else failure

def finished (r : Receipt) (xs : Chain) (e : Entry) : AppendCore.Report :=
  (⟨if r.ok then xs ++ [e] else xs, r.cap, r.space.calls, r.ok⟩, if r.ok then [] else [e])

def Protected (h after : Heap) (b : Block) (r : Receipt) : Prop :=
  (∀ i, live b = some i → r.ptr ≠ some i → after i = none) ∧
  (∀ i, live b ≠ some i → r.ptr ≠ some i → after i = h i)

private theorem inserted (part : List UInt8) (width : part.length = 48) (c : Block)
    (room : c.len + 48 ≤ c.bytes.length) :
    let raw := c.bytes.take c.len ++ part ++ c.bytes.drop (c.len + 48)
    raw.length = c.bytes.length ∧ raw.take (c.len + 48) = c.bytes.take c.len ++ part ∧
      raw.drop (c.len + 48) = c.bytes.drop (c.len + 48) := by
  have len : (c.bytes.take c.len ++ part).length = c.len + 48 := by
    rw [List.length_append, List.length_take, width, Nat.min_eq_left (by omega)]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_append, len, List.length_drop]
    omega
  · rw [List.take_append_of_le_length (Nat.le_of_eq len.symm), ← len, List.take_length]
  · rw [List.drop_append_of_le_length (Nat.le_of_eq len.symm), ← len, List.drop_length]
    rfl

-- First establish the byte-level step directly from the receipt.
private theorem commit (fits : Layout) (h : Heap) (b : Block) (xs : Chain) (cap : Nat)
    (e : Entry) (part : List UInt8) (encoded : fits e part) (width : part.length = 48)
    (before : Holds fits h b xs cap) (r : Receipt)
    (storage : GrowHeap.Represents h b 48 r)
    (spare : r.ok = true → xs.length < r.cap) :
    ∃ after last, write part h b xs.length r = some (after, last) ∧
      Holds fits after last (finished r xs e).1.chain r.cap ∧ last.ptr = r.ptr ∧
      (r.ok = false → after = h ∧ last = b) ∧ Protected h after b r := by
  obtain ⟨mid, c, ran, owned, valid, ptr, extent, used, data, denied, gone, frame⟩ := storage
  cases ok : r.ok with
  | false =>
    obtain ⟨same, eq⟩ := denied ok
    subst mid c
    exact ⟨h, b, by simp [write, ran, ok], by
      simpa [finished, ok] using
        (show Holds fits h b xs r.cap from ⟨valid, owned, extent, before.used, before.contents⟩),
      ptr, fun _ => ⟨rfl, rfl⟩, gone, frame⟩
  | true =>
    have room : c.len + 48 ≤ c.bytes.length := by
      have := spare ok
      rw [extent, used, before.used]
      omega
    obtain ⟨q, addr, src⟩ := owned (by omega)
    have selected : r.ptr = some q := ptr.symm.trans addr
    let raw := c.bytes.take c.len ++ part ++ c.bytes.drop (c.len + 48)
    have offset := used.trans before.used
    obtain ⟨length, view, _⟩ := inserted part width c room
    refine ⟨put mid q (some raw), ⟨some q, c.len + 48, raw⟩, ?_, ?_, selected.symm, ?_, ?_⟩
    · simp [write, ran, ok, selected, src, ← offset, room, raw]
    · simp only [finished, ok, if_true]
      refine ⟨⟨?_, ?_, fun p => nomatch p⟩, ?_, length.trans extent, ?_, ?_⟩
      · exact length.symm ▸ room
      · exact Nat.le_trans (Nat.le_of_eq length) valid.2.1
      · exact fun _ => ⟨q, rfl, by simp [put]⟩
      · simp [offset, Nat.add_mul]
      · change Encoding fits (xs ++ [e]) (raw.take (c.len + 48))
        rw [show raw.take (c.len + 48) = _ from view, data]
        exact .push before.contents encoded width
    · simp
    · have outside (i : Nat) (ne : r.ptr ≠ some i) : put mid q (some raw) i = mid i := by
        have neq : i ≠ q := by intro eq; exact ne (eq.symm ▸ selected)
        simp [put, neq]
      exact ⟨fun i hit ne => (outside i ne).trans (gone i hit ne),
        fun i miss ne => (outside i ne).trans (frame i miss ne)⟩

theorem append (fits : Layout) (h : Heap) (b : Block) (xs : Chain) (cap : Nat)
    (e : Entry) (part : List UInt8) (encoded : fits e part) (width : part.length = 48)
    (before : Holds fits h b xs cap)
    (answer : Option Nat) (fresh : ∀ q, answer = some q → h q = none) :
    let r := requested xs.length cap 1 b.ptr answer
    AppendC.observed GrowC.grow xs cap e answer.isNone = some (finished r xs e) ∧
      ∃ after last, write part h b xs.length r = some (after, last) ∧
        Holds fits after last (finished r xs e).1.chain r.cap ∧ last.ptr = r.ptr ∧
        (r.ok = false → after = h ∧ last = b) ∧ Protected h after b r := by
  have budget : cap ≤ WideReserve.slots 48 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 48)).mpr (before.extent ▸ before.valid.2.1)
  have room : xs.length ≤ cap := by
    have := before.valid.1
    rw [before.used, before.extent] at this
    omega
  have bound : cap < 2^64 := Nat.lt_of_le_of_lt budget (by decide)
  have le : BitVec.ofNat 64 xs.length ≤ BitVec.ofNat 64 cap := by
    simpa only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt room bound)] using room
  have size : b.bytes.length = (BitVec.ofNat 64 cap).toNat * (48 : Word).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    exact before.extent
  let r := requested xs.length cap 1 b.ptr answer
  have heap : GrowHeap.Represents h b 48 r :=
    GrowHeap.sound _ _ 1 48 b h answer le (by decide) before.valid size before.owned fresh
  have projected : r.space = space xs.length cap true answer.isNone :=
    (GrowC.projection _ _ _ _ _ room budget).trans
      (AppendCore.reserve_one _ _ _ room budget)
  constructor
  · rw [AppendC.observed, AppendC.owned _ GrowC.agrees _ _ _ _ room budget, ← projected]
    rfl
  · apply commit fits h b xs cap e part encoded width before r heap
    have enough := (HistoryTable.space_sound xs.length cap true answer.isNone room budget).2.2.2
    rw [← projected] at enough
    exact enough

run_cmd checkNativeProofAxioms ``append

end NativeProof.BucketHeap
