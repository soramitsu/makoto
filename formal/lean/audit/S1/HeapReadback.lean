import HeapSequence

/-! Read back each individual element after an arbitrary reservation
history. An equality for the concatenation alone would not suffice:
the encoder must have the stated width for every element. -/
namespace Makoto.S1.Heap.Reservation
open NativeProof.ByteReserve (Word)

variable {α : Type} {xs : List α} {len stride : Word} {x : Live}
    {encode : α → List UInt8} {d : Nat} {j : Nat} {a : α}

private theorem flatSlot (width : ∀ v, (encode v).length = d) (found : xs[j]? = some a) :
    ((xs.flatMap encode).drop (j*d)).take d = encode a := by
  induction xs generalizing j with
  | nil => simp at found
  | cons v vs ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at found
      subst v
      rw [List.flatMap_cons,Nat.zero_mul,List.drop_zero,← width a,List.take_left]
    | succ j =>
      rw [List.getElem?_cons_succ] at found
      rw [List.flatMap_cons,Nat.succ_mul,Nat.add_comm,← List.drop_drop]
      have eq : ((encode v) ++ vs.flatMap encode).drop d = vs.flatMap encode := by
        rw [← width v,List.drop_left]
      rw [eq,ih found]

theorem readSlot {c : Nat} {b : Storage} (rep : Represents encode xs c d b)
    (width : ∀ v, (encode v).length = d) (found : xs[j]? = some a) :
    (b.block.bytes.drop (j*d)).take d = encode a := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp found
  have le := Nat.mul_le_mul_right d lt
  rw [Nat.succ_mul] at le
  have hi : j*d+d ≤ b.block.len := rep.length.symm ▸ le
  have eq := flatSlot width found
  rw [← rep.contents,List.take_drop,List.take_take,Nat.min_eq_left hi,← List.take_drop] at eq
  exact eq

theorem historyReads (valid : Valid encode xs len stride x)
    (width : ∀ v, (encode v).length = stride.toNat)
    (o : Oracle) (qs : List Request) (found : xs[j]? = some a) :
    let b := (sequence len stride o x qs).storage
    (b.block.bytes.drop (j*stride.toNat)).take stride.toNat = encode a ∧
    ∀ i, i < stride.toNat → permits b b.generation (j*stride.toNat+i) := by
  have rep := (history valid o qs).1.rep
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp found
  exact ⟨readSlot rep width found,fun _ hi => fits rep lt hi⟩

theorem byteHistory {values : List UInt8} {v : UInt8}
    (valid : Valid encodeByte values len 1 x) (o : Oracle)
    (qs : List Request) (found : values[j]? = some v) :
    let b := (sequence len 1 o x qs).storage
    (b.block.bytes.drop j).take 1 = [v] ∧ permits b b.generation j := by
  obtain ⟨eq,ok⟩ := historyReads valid (fun _ => rfl) o qs found
  change ((_ : List UInt8).drop (j*1)).take 1 = [v] at eq
  have atByte := ok 0 (by decide)
  rw [Nat.mul_one] at eq
  rw [show (1 : Word).toNat = 1 by decide,Nat.mul_one,Nat.add_zero] at atByte
  exact ⟨eq,atByte⟩

end Makoto.S1.Heap.Reservation
