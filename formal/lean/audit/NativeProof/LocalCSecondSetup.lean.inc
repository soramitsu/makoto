import LocalCReuseReady
import LocalCAppendCall

/-!
The second call begins with the same caller stores as the first.
Keep the serial, both slots and the allocation images across them.
-/
namespace NativeProof.LocalCSecond
open LocalCFrame (Visible Memory Byte inside)
open LocalCPrepare (Same count Command Answer Run assigned putRun used block event)
open LocalCReuse (Ready Registered Object Plan identities)
open LocalCAppend (Spare keepGrant sameAnswer setup)
open LocalCTableInit (Zero)
open LocalCTest (word)
open LocalCEvaluation (Policy)

structure Call (v : Visible) (m : Memory) (base a b : Nat) (c : Command) : Prop where
  registry : Registered v m base a b c.key c.val
  lookup : Answer v m c.key 0 c.insert c.insert
  active : word v m 880 4 = some 1
  clear : word v m 7032 8 = some 0
  bucket : word v m 7040 8 = some 0
  flag : word v m 216 8 = some c.insert
  attempt : word v m 6976 8 = some c.refused
  row : word v m 6960 8 = some 2
  total : word v m 6968 8 = some c.rows
  drops : word v m 6984 8 = some 0
  fields : word v m 4384 8 = some 0
  descriptors : word v m 4392 8 = some 0
  spare : Spare v m
  table : Zero m 64 96
  owners : Zero m 256 608


def Fixed (j : Nat) := (j < 880 ∨ 884 ≤ j) ∧ (j < 7032 ∨ 7048 ≤ j)

variable {v : Visible} {m u : Memory} {base a b i s ptr id dst : Nat}
  {c : Command} {xs : List Byte}

theorem limit (key val : List Byte) : count key val ≤ 2 := by
  unfold count used
  split <;> split <;> decide

theorem keepObject (obj : Object v m i s ptr id dst xs) (idx : i ≤ 1)
    (src : dst = 24 ∨ dst = 7008) (ids : id = 6992 ∨ id = 7000)
    (keep : ∀ j, Fixed j → u j = m j) : Object v u i s ptr id dst xs := by
  refine obj.keep (fun _ _ => keep _ (by unfold Fixed;omega))
    (fun _ _ => keep _ (by unfold Fixed;omega)) ?_ ?_
  · intro j hj
    have ne : xs ≠ [] := by intro nil; simp [nil] at hj
    have lo := (obj.place.range ne).1
    exact keep _ (by unfold Fixed;omega)
  · exact fun _ => ⟨fun _ _ => keep _ (by unfold Fixed block;omega),
      fun _ _ => keep _ (by unfold Fixed event;omega)⟩

theorem setupRun (p : Policy) (ready : Ready v m base a b c) (plan : Plan a b c.key c.val)
    (lookup : Answer v m c.key 0 c.insert c.insert) :
    ∃ u, Run v p (setup v) m u ∧ Call v u base a b c ∧ (∀ j, Fixed j → u j = m j) := by
  have old := ready.registry.ids.counts
  obtain ⟨y,idRun,first⟩ := assigned p old.stat (a := 7040) (x := 0) (by decide) (by decide)
  have env := old.stat.after first.map
  obtain ⟨z,req,second⟩ := assigned p env (a := 7032) (x := 0) (by decide) (by decide)
  have alloc := env.after second.map
  obtain ⟨u,set,w⟩ := putRun p alloc 880 [1,0,0,0] (by decide)
  have unchanged (j : Nat) (h : (j < 880 ∨ 884 ≤ j) ∧ (j < 7032 ∨ 7048 ≤ j)) :
      u j = m j := by
    rw [w.frame,second.frame,first.frame]
    all_goals simp only [inside,List.length_cons,List.length_nil] <;> omega
  have live : LocalCMove.Readable u 880 4 := w.live
  have scalar := w.bytes
  have got : word v u 880 4 = some 1 := by
    rw [LocalCAggregate.publicWord (alloc.pub (by decide)) live]
    unfold LocalCImages.scalar
    change (LocalCFrame.window u ⟨880,4⟩).map LocalCFrame.value = [1,0,0,0] at scalar
    rw [scalar]
    rfl
  have fixed {b : Nat} (lo : 7032 ≤ b) : Same z u b 8 := w.same (by right;change 884 ≤ b;omega)

  have keep {x n : Nat} (ok : (x+n ≤ 880 ∨ 884 ≤ x) ∧ (x+n ≤ 7032 ∨ 7048 ≤ x)) :
      Same m u x n := fun _ _ => unchanged _ (by omega)
  have left := keepObject ready.registry.left (by decide) (by decide) (by decide) unchanged
  have right := keepObject ready.registry.right (by unfold used;split <;> decide)
    (by decide) (by decide) unchanged
  have now : LocalCRegrant.Counts v u (count c.key c.val) (base + count c.key c.val) :=
    ⟨alloc.after (LocalCPrepare.mapped w),(keep (by decide)).wordAt old.live,
      (keep (by decide)).wordAt old.serial,(keep (by decide)).wordAt old.tick⟩
  exact ⟨u,idRun.thenDo (req.thenDo set),⟨⟨left,right,identities left right plan now⟩,
    sameAnswer lookup (keep (by decide)),got,(fixed (by decide)).wordAt second.got,
    (fixed (by decide)).wordAt ((second.keep (by decide)).wordAt first.got),
    (keep (by decide)).wordAt ready.flag,(keep (by decide)).wordAt ready.refused,
    (keep (by decide)).wordAt ready.row,(keep (by decide)).wordAt ready.total,
    (keep (by decide)).wordAt ready.drops,(keep (by decide)).wordAt ready.fields,
    (keep (by decide)).wordAt ready.descriptors,keepGrant ready.spare (keep (by decide)),
    fun j hj => (unchanged _ (by omega)).trans (ready.table j hj),
    fun j hj => (unchanged _ (by omega)).trans (ready.owners j hj)⟩,unchanged⟩

run_cmd do
  checkNativeProofAxioms ``limit
  checkNativeProofAxioms ``keepObject
  checkNativeProofAxioms ``setupRun

end NativeProof.LocalCSecond
