import TableABI

/-!
Track the actual descriptor bytes across edits of a bucket. Equality
of payloads alone cannot tell which of two owners a replacement kept.
Only the live length determines which descriptor pairs are visible.
-/
namespace NativeProof.PayloadEdits
open ByteReserve (Block Word)
open GetAllocation (Bytes)
open GrowHeap (Heap)
open BucketLayout (Descriptor pair)
open BucketHeap (Layout Holds)
open SearchRead (Chain)

abbrev Raw := List UInt8
abbrev Pair := Raw × Raw

private def slot (raw : Raw) (i : Nat) : Pair :=
  let part := raw.drop (i * 48)
  (part.take 24, (part.drop 24).take 24)

private def parse (raw : Raw) (n : Nat) := (List.range n).map (slot raw)

def entries (b : Block) : List Pair := parse b.bytes (b.len / 48)

theorem events (b : Block) :
    TableDrop.fields b = (entries b).map (fun e => DropC.Event.fields e.1 e.2) := by
  rw [entries, parse, List.map_map]
  rfl

variable {h after : Heap} {b last : Block} {xs : Chain} {cap i : Nat}
  {fits : Layout} {repr : Descriptor} {old incoming : Raw}

theorem count (view : Holds fits h b xs cap) : (entries b).length = xs.length := by
  simp [entries, parse, view.used]

theorem at_fields (before : Holds (pair repr) h b xs cap) (hit : i < xs.length) :
    ∃ a v, (entries b)[i]? = some (a, v) ∧ repr xs[i].1 a ∧ repr xs[i].2 v := by
  obtain ⟨left, _, right, spare, src, start, _, _, _, ⟨a, v, rfl, wa, wv, key, value⟩, _⟩ :=
    BucketLayout.split_at before i hit
  refine ⟨a, v, ?_, key, value⟩
  have inside : i < (entries b).length := by rw [count before]; exact hit
  rw [List.getElem?_eq_getElem inside]
  have tail : b.bytes.drop (i * 48) = a ++ v ++ (right ++ spare) := by
    rw [src, ← start, List.append_assoc, List.append_assoc, List.drop_left]
  simp only [entries, parse, List.getElem_map, List.getElem_range, slot, tail, List.append_assoc,
    List.take_left' wa, List.drop_left' wa, List.take_left' wv]

private theorem spare (data tail : Raw) (n : Nat) (room : n * 48 ≤ data.length) :
    parse (data ++ tail) n = parse data n := by
  apply List.map_congr_left
  intro j mem
  have hit := List.mem_range.mp mem
  have first : 24 ≤ (data.drop (j * 48)).length := by rw [List.length_drop]; omega
  have second : 24 ≤ ((data.drop (j * 48)).drop 24).length := by
    rw [List.length_drop, List.length_drop]
    omega
  rw [slot, slot, List.drop_append_of_le_length (by omega : j * 48 ≤ data.length),
    List.take_append_of_le_length first, List.drop_append_of_le_length first,
    List.take_append_of_le_length second]

private theorem join (left right : Raw) (n m : Nat) (width : left.length = n * 48) :
    parse (left ++ right) (n + m) = parse left n ++ parse right m := by
  induction m with
  | zero => simp [spare left right n (Nat.le_of_eq width.symm), show parse right 0 = [] from rfl]
  | succ m ih =>
    have next : slot (left ++ right) (n + m) = slot right m := by
      rw [slot, slot, Nat.add_mul, ← width, ← List.drop_drop, List.drop_left]
    simp only [Nat.add_succ, parse, List.range_succ, List.map_append, List.map_singleton]
    rw [show (List.range (n + m)).map (slot (left ++ right)) = _ from ih, next, List.append_assoc]
    rfl

private theorem middle (left key value right : Raw) (n m : Nat)
    (offset : left.length = n * 48) (a : key.length = 24) (v : value.length = 24) :
    parse (left ++ key ++ value ++ right) (n + 1 + m) =
      parse left n ++ [(key, value)] ++ parse right m := by
  have len : (left ++ key ++ value).length = (n + 1) * 48 := by
    rw [List.length_append, List.length_append, offset, a, v]
    omega
  have one : parse (key ++ value) 1 = [(key, value)] := by
    change [slot (key ++ value) 0] = _
    have endPart : value.take 24 = value := by rw [← v, List.take_length]
    simp [slot, List.take_left' a, List.drop_left' a, endPart]
  rw [join _ _ _ _ len, List.append_assoc left, join _ _ _ _ offset, one]

theorem replace (before : Holds (pair repr) h b xs cap) (hit : i < xs.length)
    {v : Bytes} (value : repr v incoming) (width : incoming.length = 24)
    (ran : ReplaceBytes.run h b i incoming = some (after, last, old)) :
    ∃ (left : List Pair) (e : Pair) (right : List Pair),
      entries b = left ++ [e] ++ right ∧ left.length = i ∧ old = e.2 ∧
      entries last = left ++ [(e.1, incoming)] ++ right := by
  obtain ⟨_, _, _, _, done, _, size, _, _, len, ⟨left, key, rest, offset, kw, src, dst⟩, _⟩ :=
    ReplaceBytes.replace _ _ _ _ _ _ _ _ value width before hit
  rw [ran, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at done
  obtain ⟨rfl, rfl, rfl⟩ := done
  let n := xs.length - i - 1
  have extent : b.len / 48 = i + 1 + n := by
    rw [before.used, Nat.mul_div_cancel _ (by decide)]
    unfold n
    omega
  refine ⟨parse left i, (key, old), parse rest n, ?_, by simp [parse], rfl, ?_⟩
  · rw [entries, extent, src, middle _ _ _ _ _ _ offset kw size]
  · rw [entries, len, extent, dst, middle _ _ _ _ _ _ offset kw width]

theorem erase (before : Holds (pair repr) h b xs cap) (hit : i < xs.length)
    (ran : EraseBytes.run h b i = some (after, last, old)) :
    ∃ (left : List Pair) (e : Pair) (right : List Pair),
      entries b = left ++ [e] ++ right ∧ left.length = i ∧ old = e.1 ++ e.2 ∧
      entries last = left ++ right := by
  obtain ⟨_, _, _, _, done, _, _, saved, _, _, len, _, _, shifted, _⟩ :=
    EraseBytes.erase before _ hit
  rw [ran, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at done
  obtain ⟨rfl, rfl, rfl⟩ := done
  obtain ⟨left, _, right, extra, src, start, width, endSize, _, ⟨key, val, rfl, kw, vw, _, _⟩, _⟩ :=
    BucketLayout.split_at before i hit
  let n := xs.length - i - 1
  have total : b.len / 48 = i + 1 + n := by
    rw [before.used, Nat.mul_div_cancel _ (by decide)]
    unfold n
    omega
  have shorter : last.len = (i + n) * 48 := by
    rw [before.used] at len
    unfold n
    omega
  have leftEnd : b.bytes.take (i * 48) = left := by
    rw [src, List.append_assoc, List.append_assoc, List.take_left' start]
  have rightEnd : (left ++ (key ++ val)).length = (i + 1) * 48 := by
    rw [List.length_append, start, width]
    omega
  have tail : (b.bytes.drop ((i+1) * 48)).take (n * 48) = right := by
    rw [src, List.append_assoc, List.drop_left' rightEnd, List.take_left' endSize]
  have eq : last.bytes = left ++ right ++ last.bytes.drop last.len := by
    rw [leftEnd, tail] at shifted
    rw [← shifted, List.take_append_drop]
  refine ⟨parse left i, (key, val), parse right n, ?_, by simp [parse], ?_, ?_⟩
  · rw [entries, total, src, List.append_assoc (left ++ (key ++ val)), ← List.append_assoc left,
        middle _ _ _ _ _ _ start kw vw, spare right extra n (Nat.le_of_eq endSize.symm)]
  · rw [saved, src, List.append_assoc, List.append_assoc, List.drop_left' start, List.take_left' width]
  · have room : (i + n) * 48 ≤ (left ++ right).length := by
      rw [List.length_append, start, endSize, Nat.add_mul]
      exact Nat.le_refl _
    rw [entries, eq, shorter, Nat.mul_div_cancel _ (by decide), spare _ _ _ room,
        join _ _ _ _ start]

-- The allocator replay supplies the original live bytes even when
-- appending required reallocation. Keep the order of both fields.
theorem append (before : Holds fits h b xs cap) (d : TableHeap.Data)
    (key : d.key.length = 24) (value : d.value.length = 24)
    {answer : Option Nat} (fresh : ∀ q, answer = some q → h q = none)
    (ok : (GrowC.requested xs.length cap 1 b.ptr answer).ok = true)
    (ran : BucketHeap.write (d.key ++ d.value) h b xs.length
      (GrowC.requested xs.length cap 1 b.ptr answer) = some (after, last)) :
    entries last = entries b ++ [(d.key, d.value)] := by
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
  let r := GrowC.requested xs.length cap 1 b.ptr answer
  have storage : GrowHeap.Represents h b 48 r :=
    GrowHeap.sound _ _ 1 48 b h answer le (by decide) before.valid size before.owned fresh
  obtain ⟨mid, c, steps, owned, _, ptr, extent, used, copied, _⟩ := storage
  have cost : r.space = HistoryTable.space xs.length cap true answer.isNone :=
    (GrowC.projection _ _ _ _ _ room budget).trans
      (AppendCore.reserve_one _ _ _ room budget)
  have enough := (HistoryTable.space_sound xs.length cap true answer.isNone room budget).2.2.2
  rw [← cost] at enough
  have spareSlot : xs.length < r.cap := enough ok
  have capacity : xs.length * 48 + 48 ≤ c.bytes.length := by rw [extent]; omega
  obtain ⟨q, addr, src⟩ := owned (by omega)
  have selected : r.ptr = some q := ptr.symm.trans addr
  have len : (b.bytes.take b.len).length = xs.length * 48 := by
    rw [List.length_take, Nat.min_eq_left before.valid.1, before.used]
  have prefixEq : parse (b.bytes.take b.len) xs.length = entries b := by
    simpa only [List.take_append_drop, entries, show b.len / 48 = xs.length by simp [before.used]]
      using (spare _ (b.bytes.drop b.len) xs.length (Nat.le_of_eq len.symm)).symm
  rw [used, before.used] at copied
  change BucketHeap.write _ _ _ _ r = _ at ran
  have granted : r.ok = true := ok
  simp only [BucketHeap.write, steps, Option.bind_eq_bind, Option.bind_some,
    granted, Bool.not_true, Bool.false_eq_true, if_false, selected, src, if_pos capacity,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ran
  rw [← ran.2, entries]
  dsimp only
  rw [copied, ← List.append_assoc, show (xs.length * 48 + 48) / 48 = xs.length + 1 + 0 by omega,
      middle _ _ _ _ _ _ (by simpa [before.used] using len) key value]
  rw [show parse _ 0 = [] from rfl, List.append_nil]
  simpa [before.used] using congrArg (· ++ [(d.key, d.value)]) prefixEq

run_cmd do
  checkNativeProofAxioms ``events
  checkNativeProofAxioms ``count
  checkNativeProofAxioms ``at_fields
  checkNativeProofAxioms ``replace
  checkNativeProofAxioms ``erase
  checkNativeProofAxioms ``append

end NativeProof.PayloadEdits
