import BucketHeap

/-!
The live prefix can be split at any reached index. This relation
permits multiple encodings of a descriptor, including different
addresses for equal payloads. Spare capacity has no content constraint.
-/
namespace NativeProof.BucketLayout
open GetAllocation (Bytes)
open SearchRead (Chain)
open AppendCore (Entry)
open ByteReserve (Block)
open GrowHeap (Heap put)
open BucketHeap (Encoding Holds Layout)

abbrev Descriptor := Bytes → List UInt8 → Prop

def pair (repr : Descriptor) (e : Entry) (part : List UInt8) : Prop :=
  ∃ a b, part = a ++ b ∧ a.length = 24 ∧ b.length = 24 ∧ repr e.1 a ∧ repr e.2 b

variable {fits : Layout} {xs : Chain} {h : Heap} {b : Block} {cap : Nat}

theorem extent {raw : List UInt8} (view : Encoding fits xs raw) :
    raw.length = xs.length * 48 := by
  induction view with
  | empty => rfl
  | push _ _ width ih => simp [width, ih, Nat.add_mul]

theorem join {ys : Chain} {l r : List UInt8} (a : Encoding fits xs l) (c : Encoding fits ys r) :
    Encoding fits (xs ++ ys) (l ++ r) := by
  induction c with
  | empty => simpa using a
  | push _ encoded width ih =>
    rw [← List.append_assoc, ← List.append_assoc]
    exact .push ih encoded width

private theorem cut {raw : List UInt8} (view : Encoding fits xs raw)
    (i : Nat) (hit : i < xs.length) :
    ∃ left part right, raw = left ++ part ++ right ∧ part.length = 48 ∧
      Encoding fits (xs.take i) left ∧ fits xs[i] part ∧ Encoding fits (xs.drop (i+1)) right := by
  induction view with
  | empty => simp at hit
  | @push ys data e last initial encoded width ih =>
    by_cases earlier : i < ys.length
    · obtain ⟨l, m, r, eq, len, first, elem, tail⟩ := ih earlier
      rw [List.take_append_of_le_length (Nat.le_of_lt earlier),
        List.getElem_append_left earlier, List.drop_append_of_le_length earlier]
      exact ⟨l, m, r ++ last, by rw [eq, List.append_assoc], len, first, elem,
        .push tail encoded width⟩
    · have eq : i = ys.length := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hit
        omega
      subst i
      rw [List.take_left, List.getElem_append_right (Nat.le_refl _),
        List.drop_eq_nil_of_le (by simp)]
      exact ⟨data, last, [], by simp, width, initial, by simpa using encoded, .empty⟩

theorem split_at (before : Holds fits h b xs cap) (i : Nat) (hit : i < xs.length) :
    ∃ left part right spare, b.bytes = left ++ part ++ right ++ spare ∧
      left.length = i * 48 ∧ part.length = 48 ∧ right.length = (xs.length - i - 1) * 48 ∧
      Encoding fits (xs.take i) left ∧ fits xs[i] part ∧ Encoding fits (xs.drop (i+1)) right := by
  obtain ⟨l, m, r, eq, len, first, elem, tail⟩ := cut before.contents i hit
  refine ⟨l, m, r, b.bytes.drop b.len, ?_, ?_, len, ?_, first, elem, tail⟩
  · rw [← eq, List.take_append_drop]
  · rw [extent first, List.length_take, Nat.min_eq_left (Nat.le_of_lt hit)]
  · rw [extent tail, List.length_drop, Nat.sub_sub]

theorem bound (before : Holds fits h b xs cap) : xs.length ≤ WideReserve.slots 48 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 48)).mpr
  rw [← before.used]
  exact Nat.le_trans before.valid.1 before.valid.2.1

theorem address (before : Holds fits h b xs cap) (pos : 0 < xs.length) :
    ∃ i, b.ptr = some i ∧ h i = some b.bytes := by
  have room := before.valid.1
  rw [before.used] at room
  exact before.owned (by omega)

theorem install {ys : Chain} {q : Nat} (before : Holds fits h b xs cap) (ptr : b.ptr = some q)
    (data : List UInt8) (size : data.length = b.bytes.length)
    (layout : Encoding fits ys (data.take (ys.length * 48))) :
    Holds fits (put h q (some data)) ⟨some q, ys.length * 48, data⟩ ys cap := by
  have room := extent layout
  rw [List.length_take] at room
  refine ⟨⟨?_, ?_, fun e => nomatch e⟩, ?_, size.trans before.extent, rfl, layout⟩
  · exact Nat.le_trans (Nat.le_of_eq room.symm) (Nat.min_le_right ..)
  · exact Nat.le_trans (Nat.le_of_eq size) before.valid.2.1
  · exact fun _ => ⟨q, rfl, by simp [put]⟩

run_cmd do
  checkNativeProofAxioms ``extent
  checkNativeProofAxioms ``join
  checkNativeProofAxioms ``split_at
  checkNativeProofAxioms ``bound
  checkNativeProofAxioms ``address
  checkNativeProofAxioms ``install

end NativeProof.BucketLayout
