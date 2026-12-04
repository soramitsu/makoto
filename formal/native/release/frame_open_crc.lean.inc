import FrameSuccessCrc

namespace Norito.Release.FrameOpen
open Norito.Release.HeaderContract Norito.Release.FrameSuccess Norito.Release.CrcCopy MakotoPkg.m_frame

/-- The reader's zero-span branch bypasses the helper. A positive span supplies
    the physical source pointer and length at its read-only CRC call. -/
inductive RangeRun (orig : Heap) (base : Word) (start used : Nat) (stack stackSize : Int) :
    Word → Heap → Prop
  | empty (zero : start = used) : RangeRun orig base start used stack stackSize 0 orig
  | helper (nonempty : start < used)
      (separate : (base.toNat:Int)+start+(used-start : Nat) ≤ stack ∨ stack+stackSize ≤ (base.toNat:Int)+start)
      (call : CrcCopyResult.Run orig ((base.toNat:Int)+start) none (used-start) stack stackSize result final) :
      RangeRun orig base start used stack stackSize result final

/-- The range tested by the frame reader has the signed package's checksum,
    and all caller-visible memory still contains its original bytes. -/
theorem rangeCheck (xs : List Byte) (start used : Nat) (ret : Word) (base : Word) (orig final : Heap)
    (outsideMem unseen : FrameSuccess.Mem) (visible : Word → Bool) (stack stackSize : Int)
    (bounds : start ≤ used ∧ used ≤ xs.length) (nonwrap : base.toNat+used ≤ 2^64)
    (mapping : observe base visible unseen orig = view xs outsideMem)
    (loan : ∀ j : Word, start ≤ j.toNat → j.toNat < used → visible j = true)
    (privateStack : ∀ j : Word, visible j = true → outside ((base+j).toNat : Int) stack stackSize)
    (trace : RangeRun orig base start used stack stackSize ret final) :
    ((if start = used then (0 : Word) else ret).toNat : Int) = sf_checksum (asSource xs) start used ∧
    observe base visible unseen final = view xs outsideMem := by
  let pre := xs.take start
  let data := (xs.drop start).take (used-start)
  let tail := (xs.drop start).drop (used-start)
  obtain ⟨hp,hd,split⟩ := splitBuffer xs start (used-start) (by omega)
  change pre.length = start at hp
  change data.length = used-start at hd
  change pre++data++tail = xs at split
  have endAt : pre.length + data.length = used := by omega
  have wire := checksumSpan pre data tail
  rw [split,endAt,hp] at wire
  cases trace with
  | empty zero =>
    have noData : data = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [if_pos zero,wire,noData]
    exact ⟨rfl,mapping⟩
  | helper positive separate call =>
    have yes := CrcCopyResult.returned call separate (by simp)
    obtain ⟨reg,mem⟩ := yes
    rw [nativeInput,← hd,← hp] at reg
    have ready : readInput ((base.toNat:Int)+pre.length) data.length orig = data := by
      apply sourceBytes
      apply sealInput base pre data tail outsideMem unseen visible orig (by omega) (split ▸ mapping)
      intro j lo hi; exact loan j (by omega) (by omega)
    rw [ready] at reg
    rw [if_neg (by omega),wire,reg]
    refine ⟨rfl,(readOnlyView base visible unseen orig _ ?_).trans mapping⟩
    intro j seen; exact mem _ (privateStack j seen)

#print axioms rangeCheck
end Norito.Release.FrameOpen
