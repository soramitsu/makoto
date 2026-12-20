import LocalCReusePair
import LocalCReuseLookupState
import LocalCRowState

/-!
Keep the registration and caller state at the two cut points, just
before record_inputs and immediately after lookup_end. Earlier log
entries need not survive reuse of the event array.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Visible Memory Byte)
open LocalCPrepare (Same count Command)
open LocalCAppend (Spare keepGrant)
open LocalCTableInit (Zero)
open LocalCTest (word)

structure Ready (v : Visible) (m : Memory) (base a b : Nat) (c : Command) : Prop where
  registry : Registered v m base a b c.key c.val
  flag : word v m 216 8 = some c.insert
  refused : word v m 6976 8 = some c.refused
  row : word v m 6960 8 = some 2
  total : word v m 6968 8 = some c.rows
  outside : word v m 880 4 = some 0
  drops : word v m 6984 8 = some 0
  fields : word v m 4384 8 = some 0
  descriptors : word v m 4392 8 = some 0
  spare : Spare v m
  table : Zero m 64 96
  owners : Zero m 256 608

variable {v : Visible} {m u : Memory} {base a b : Nat} {c : Command} {key val : List Byte}

theorem Pair.ready (pair : Pair v m u (count key val) a b c.key c.val)
    (old : LocalCRow.Carried v m key val) (flag : word v m 216 8 = some c.insert)
    (refused : word v m 6976 8 = some c.refused) (row : word v m 6960 8 = some 2)
    (total : word v m 6968 8 = some c.rows) : Ready v u (count key val) a b c := by
  have keep {x n : Nat} (ok : ∀ i, i < n → Fixed (x+i)) : Same m u x n :=
    fun i hi => pair.frame _ (ok i hi)
  refine ⟨pair.registry,(keep ?_).wordAt flag,(keep ?_).wordAt refused,
    (keep ?_).wordAt row,(keep ?_).wordAt total,(keep ?_).wordAt old.outside,
    (keep ?_).wordAt old.drops,(keep ?_).wordAt old.fields,(keep ?_).wordAt old.descriptors,
    keepGrant old.spare (keep ?_),fun j hj => (pair.frame _ ?_).trans (old.table j hj),
    fun j hj => (pair.frame _ ?_).trans (old.owners j hj)⟩
  all_goals unfold Fixed; intros; omega

theorem Ready.after (old : Ready v m base a b c) (plan : Plan a b c.key c.val)
    (searched : Searched v m u c.insert c.key) : Ready v u base a b c := by
  have left := searched.left old.registry.left
  have right := searched.right old.registry.right
  have counts := searched.counts old.registry.ids.counts
  refine ⟨⟨left,right,identities left right plan counts⟩,
    (searched.same (by decide)).wordAt old.flag,(searched.same (by decide)).wordAt old.refused,
    (searched.same (by decide)).wordAt old.row,(searched.same (by decide)).wordAt old.total,
    (searched.same (by decide)).wordAt old.outside,(searched.same (by decide)).wordAt old.drops,
    (searched.same (by decide)).wordAt old.fields,(searched.same (by decide)).wordAt old.descriptors,
    keepGrant old.spare (searched.same (by decide)),?_,?_⟩
  · exact fun j hj => (searched.frame _ (by omega)).trans (old.table j hj)
  · exact fun j hj => (searched.frame _ (by omega)).trans (old.owners j hj)

run_cmd do
  checkNativeProofAxioms ``Pair.ready
  checkNativeProofAxioms ``Ready.after

end NativeProof.LocalCReuse
