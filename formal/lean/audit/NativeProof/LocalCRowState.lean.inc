import LocalCSnapshotState
import LocalCPrepareCaller

/-!
The loop header changes only row, then conditionally assigns the new
command and clears incoming. The row count, serial, owner and registry
state, three log counts and every payload byte stay fixed. Carry the
historical records as well as the safety property for dropped bytes.
-/
namespace NativeProof.LocalCRow
open LocalCFrame (Visible Memory Byte)
open LocalCPrepare (Static Same Updated count used event heap)
open LocalCSnapshot (EndRow)
open LocalCTableInit (Zero)
open LocalCTest (word)
open LocalCCleanup (Gone)
open LocalCArena (Allocations)
open LocalCAppend (Spare keepGrant)

def Outside (j : Nat) :=
  (j < 216 ∨ 224 ≤ j) ∧ (j < 6960 ∨ 6968 ≤ j) ∧
  (j < 6976 ∨ 6984 ≤ j) ∧ (j < 6992 ∨ 7008 ≤ j)

structure Branch (v : Visible) (m z : Memory) (rows insert refused : Nat) : Prop where
  s : Static v z
  frame : ∀ j, Outside j → z j = m j
  index : word v z 6960 8 = some 2
  total : word v z 6968 8 = some rows
  exit : rows < 2 → Updated v m z 6960 2
  next : 2 ≤ rows → word v z 216 8 = some insert ∧ word v z 6976 8 = some refused ∧ Zero z 6992 16

structure Carried (v : Visible) (z : Memory) (key val : List Byte) : Prop where
  table : Zero z 64 96
  owners : Zero z 256 608
  spare : Spare v z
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

variable {v : Visible} {m u z : Memory} {key val : List Byte}
  {i n total rows ins r : Nat}

theorem Branch.gone (b : Branch v m z rows ins r) (idx : i < 2) (bound : total ≤ 2)
    (old : Gone m total i n) : Gone z total i n := by
  refine ⟨old.1.keep ?_ ?_,?_⟩
  · exact fun _ _ => b.frame _ (by unfold Outside;omega)
  · exact fun _ _ => b.frame _ (by unfold Outside event;omega)
  · intro j hj
    rw [b.frame _ (by unfold Outside heap;omega)]
    exact old.2 j hj

theorem Branch.carry (b : Branch v m z rows ins r) (e : EndRow v u m key val) :
    Carried v z key val := by
  have keep {a n : Nat} (h : ∀ j, j < n → Outside (a+j)) : Same m z a n :=
    fun j hj => b.frame _ (h j hj)
  have bound : count key val ≤ 2 := by cases key <;> cases val <;> simp [count,used]
  have history := e.allocated.keep (u := z) (fun _ _ _ _ =>
    b.frame _ (by unfold Outside event;omega))
  refine ⟨?_,?_,keepGrant e.spare (keep ?_), (keep ?_).wordAt e.live,
    (keep ?_).wordAt e.serial, (keep ?_).wordAt e.outside, (keep ?_).wordAt e.drops,
    (keep ?_).wordAt e.tick, (keep ?_).wordAt e.fields, (keep ?_).wordAt e.descriptors,
    history, fun ne => b.gone (by decide) bound (e.keyGone ne),
    fun ne => b.gone (by unfold used;split <;> decide) bound (e.valGone ne)⟩
  · intro j hj
    rw [b.frame _ (by unfold Outside;omega)]
    exact e.table j hj
  · intro j hj
    rw [b.frame _ (by unfold Outside;omega)]
    exact e.owners j hj
  all_goals intro j hj;unfold Outside;omega

run_cmd do
  checkNativeProofAxioms ``Branch.gone
  checkNativeProofAxioms ``Branch.carry

end NativeProof.LocalCRow
