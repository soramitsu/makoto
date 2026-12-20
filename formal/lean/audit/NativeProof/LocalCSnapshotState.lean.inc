import LocalCArenaJournal

/-!
State at the end of a refused row, before the caller increments row.
The three counter stores do not erase the backing arrays, reanimate
any payload, or change the identity assigned to the next allocation.
-/
namespace NativeProof.LocalCSnapshot
open LocalCFrame (Visible Memory Byte)
open LocalCPrepare (Static Updated count Same used event heap)
open LocalCTableInit (Zero)
open LocalCTest (word)
open LocalCCleanup (Outcome Gone)
open LocalCArena (Allocations)
open LocalCAppend (Spare keepGrant)

structure Resets (v : Visible) (m u t z : Memory) : Prop where
  drops : Updated v m u 6984 0
  tick : Updated v u t 888 0
  fields : Updated v t z 4384 0

def Outside (j : Nat) :=
  (j < 6984 ∨ 6992 ≤ j) ∧ (j < 888 ∨ 896 ≤ j) ∧ (j < 4384 ∨ 4392 ≤ j)

structure EndRow (v : Visible) (m z : Memory) (key val : List Byte) : Prop where
  s : Static v z
  frame : ∀ j, Outside j → z j = m j
  table : Zero z 64 96
  owners : Zero z 256 608
  spare : Spare v z
  row : word v z 6960 8 = some 1
  live : word v z 864 8 = some 0
  serial : word v z 872 8 = some (count key val)
  outside : word v z 880 4 = some 0
  drops : word v z 6984 8 = some 0
  tick : word v z 888 8 = some 0
  fields : word v z 4384 8 = some 0
  descriptors : word v z 4392 8 = some 0
  allocated : Allocations z key val
  keyGone : key ≠ [] → Gone z (count key val) 0 key.length
  valGone : val ≠ [] → Gone z (count key val) (used 0 key) val.length

variable {v : Visible} {m u t z : Memory} {key val : List Byte} {i n total : Nat}

theorem Resets.frame (r : Resets v m u t z) (j : Nat) (h : Outside j) : z j = m j := by
  unfold Outside at h
  rw [r.fields.frame,r.tick.frame,r.drops.frame]
  all_goals simp only [LocalCFrame.inside] <;> omega

theorem Resets.gone (r : Resets v m u t z) (index : i < 2) (bound : total ≤ 2)
    (old : Gone m total i n) : Gone z total i n := by
  refine ⟨old.1.keep ?_ ?_,?_⟩
  · exact fun _ _ => r.frame _ (by unfold Outside;omega)
  · exact fun _ _ => r.frame _ (by unfold Outside event;omega)
  · intro j hj
    rw [r.frame _ (by unfold Outside heap;omega)]
    exact old.2 j hj

theorem endRow (s : Static v m) (done : Outcome v m key val) (alloc : Allocations m key val)
    (desc : word v m 4392 8 = some 0) (r : Resets v m u t z) : EndRow v m z key val := by
  have kept {a n : Nat} (h : ∀ j, j < n → Outside (a+j)) : Same m z a n :=
    fun j hj => r.frame _ (h j hj)
  have bound : count key val ≤ 2 := by cases key <;> cases val <;> simp [count,used]
  have drops : Same u z 6984 8 := (r.tick.keep (by decide)).trans (r.fields.keep (by decide))
  refine ⟨s.after (r.drops.map.trans (r.tick.map.trans r.fields.map)),r.frame,?_,?_,
    keepGrant done.spare (kept ?_), (kept ?_).wordAt done.row, (kept ?_).wordAt done.live,
    (kept ?_).wordAt done.serial, (kept ?_).wordAt done.outside, drops.wordAt r.drops.got,
    (r.fields.keep (by decide)).wordAt r.tick.got, r.fields.got, (kept ?_).wordAt desc,
    alloc.keep ?_,fun ne => r.gone (by decide) bound (done.keyGone ne),
    fun ne => r.gone (by unfold used;split <;> decide) bound (done.valGone ne)⟩
  · intro j hj
    rw [r.frame _ (by unfold Outside;omega)]
    exact done.table j hj
  · intro j hj
    rw [r.frame _ (by unfold Outside;omega)]
    exact done.owners j hj
  all_goals first
    | (intro j hj;unfold Outside;omega)
    | (intro j hj k hk;apply r.frame;unfold Outside event;omega)

run_cmd do
  checkNativeProofAxioms ``Resets.frame
  checkNativeProofAxioms ``Resets.gone
  checkNativeProofAxioms ``endRow

end NativeProof.LocalCSnapshot
