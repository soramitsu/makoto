import LocalCSecondCommitOwnership
import LocalCSecondInsert

/-!
Collect the successful second command at owner commit. The only table
cell modified by this insertion is the bucket selected by the key.
Caller counters and the earlier lookup answer survive both updates.
-/
namespace NativeProof.LocalCSecond
open LocalCFrame (Visible Memory Byte)
open LocalCPrepare (Command count Same Untouched block event Answer)
open LocalCAppend (target Returned)
open LocalCSecondGrant (Settled Ownership Committed settled ownership unchanged)
open LocalCReuse (Plan)
open LocalCEntry (cell)
open LocalCTableInit (Zero)
open LocalCHash (bucket)
open LocalCTest (word)

structure Post (v : Visible) (z : Memory) (base a b : Nat) (c : Command) : Prop where
  settled : Settled v z base a b c.key c.val (pair a b c.key c.val)
  ownership : Ownership v z base a b c.key c.val
  row : word v z 6960 8 = some 2
  total : word v z 6968 8 = some c.rows
  drops : word v z 6984 8 = some 0
  fields : word v z 4384 8 = some 0
  descriptors : word v z 4392 8 = some 0
  flag : word v z 216 8 = some c.insert
  attempt : word v z 6976 8 = some c.refused
  lookup : Answer v z c.key 0 c.insert c.insert
  otherTable : ∀ i, i < 4 → i ≠ (bucket c.key).val → Zero z (cell i) 24

variable {v : Visible} {m t w z : Memory} {base a b i : Nat} {c : Command}

theorem otherCell (call : Call v m base a b c)
    (push : Push v m t base a b c.key c.val)
    (reset : Returned v t w)
    (owner : Committed v w z base (base+count c.key c.val) c.key c.val)
    (idx : i < 4) (ne : i ≠ (bucket c.key).val) : Zero z (cell i) 24 := by
  have low : 64 ≤ cell i := by unfold cell;omega
  have high : cell i+24 ≤ 160 := by unfold cell;omega
  have old : Zero m (cell i) 24 := LocalCEntry.zeroPart call.table low high
  have keep : Same t z (cell i) 24 := unchanged reset owner (by omega)
  intro j hj
  rw [keep _ hj,push.frame]
  · exact old j hj
  · unfold Untouched block event
    omega
  · omega
  · omega
  · unfold target cell
    omega

theorem post (call : Call v m base a b c)
    (push : Push v m t base a b c.key c.val)
    (reset : Returned v t w)
    (owner : Committed v w z base (base+count c.key c.val) c.key c.val)
    (plan : Plan a b c.key c.val) : Post v z base a b c := by
  have state := settled push call.registry.left call.registry.right reset owner
  have keep {addr n : Nat} (ok : addr+n ≤ 64 ∨ (160 ≤ addr ∧ addr+n ≤ 256) ∨
      (4384 ≤ addr ∧ addr+n ≤ 4400) ∨ (6960 ≤ addr ∧ addr+n ≤ 7032)) :
      Same m z addr n :=
    (pushSame push (by omega)).trans (unchanged reset owner (by omega))
  exact ⟨state,ownership plan state,(keep (by decide)).wordAt call.row,
    (keep (by decide)).wordAt call.total,(keep (by decide)).wordAt call.drops,
    (keep (by decide)).wordAt call.fields,(keep (by decide)).wordAt call.descriptors,
    (keep (by decide)).wordAt call.flag,(keep (by decide)).wordAt call.attempt,
    ⟨(keep (by decide)).wordAt call.lookup.selected,(keep (by decide)).wordAt call.lookup.chain,
      (keep (by decide)).wordAt call.lookup.pos,(keep (by decide)).wordAt call.lookup.found,
      (keep (by decide)).wordAt call.lookup.growth,(keep (by decide)).wordAt call.lookup.capacity⟩,
    fun _ => otherCell call push reset owner⟩

run_cmd do
  checkNativeProofAxioms ``otherCell
  checkNativeProofAxioms ``post

end NativeProof.LocalCSecond
