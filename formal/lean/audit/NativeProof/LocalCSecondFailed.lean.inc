import LocalCSecondPair
import LocalCSecondFailureReturn

/-!
Preserve the grant record across the destructor and caller reset.
The drop index starts at zero on this row while the allocation serial
continues from the first row. Neither is inferred from pointer equality.
-/
namespace NativeProof.LocalCSecond
open LocalCFrame (Memory Visible Byte evaluate accesses)
open LocalCPrepare (Command Static Same count used event Answer)
open LocalCAppend (Returned Spare sameAnswer keepGrant)
open LocalCCleanup (Kept)
open LocalCRegrant (Captured)
open LocalCTableInit (Zero)
open LocalCTest (word)

structure Failed (v : Visible) (z : Memory) (base a b : Nat) (c : Command) : Prop where
  stat : Static v z
  table : Zero z 64 96
  owners : Zero z 256 608
  spare : Spare v z
  lookup : Answer v z c.key 0 1 1
  flag : word v z 216 8 = some 1
  request : word v z 7032 8 = some 48
  bucket : word v z 7040 8 = some 0
  outside : word v z 880 4 = some 0
  row : word v z 6960 8 = some 2
  total : word v z 6968 8 = some c.rows
  fields : word v z 4384 8 = some 0
  descriptors : word v z 4392 8 = some 0
  live : word v z 864 8 = some 0
  serial : word v z 872 8 = some (base+count c.key c.val)
  drops : word v z 6984 8 = some (count c.key c.val)
  tick : word v z 888 8 = some (count c.key c.val + count c.key c.val)
  keyGone : c.key ≠ [] → Captured z 0 base a c.key.length ∧
    Gone z base (count c.key c.val) 0 a c.key.length
  valGone : c.val ≠ [] → Captured z (used 0 c.key) (used base c.key) b c.val.length ∧
    Gone z base (count c.key c.val) (used 0 c.key) b c.val.length

variable {v : Visible} {m t u z : Memory} {c : Command}
  {base total a b i ptr n j serial : Nat}

theorem Gone.after (gone : Gone u base total i ptr n) (back : Returned v u z) (lo : 8192 ≤ ptr) :
    Gone z base total i ptr n := by
  refine ⟨gone.1.keep ?_ ?_,?_⟩
  · exact fun _ _ => back.same _ (by omega)
  · exact fun _ _ => back.same _ (by unfold event;omega)
  · intro k hk
    rw [back.same _ (by omega)]
    exact gone.2 k hk

theorem Gone.inaccessible (gone : Gone z base total i ptr n) (lt : j < n) :
    evaluate z (.load (ptr+j) 1) = none ∧ evaluate z (.release ptr n) = none := by
  constructor
  · cases step : evaluate z (.load (ptr+j) 1) with
    | none => rfl
    | some e =>
      obtain ⟨_,ok⟩ := (accesses step).2.2.1 (ptr+j)
        (by simp [LocalCFrame.source,LocalCFrame.inside])
      rw [gone.2 j lt] at ok
      cases ok
  · cases step : evaluate z (.release ptr n) with
    | none => rfl
    | some e =>
      have ok := ((accesses step).2.2.2 (ptr+j)
        (by simp [LocalCFrame.target,LocalCFrame.inside,lt])).1
      rw [gone.2 j lt] at ok
      cases ok

theorem history (fail : Denied v m t) (done : Finished v t u base a b c.key c.val)
    (back : Returned v u z) (old : Captured m i serial ptr n) (lt : i < count c.key c.val) :
    Captured z i serial ptr n := by
  have bound := limit c.key c.val
  have same : Same m z (event i) 32 := by
    apply Same.trans (u := t) _ ((done.history i lt).trans _)
    · exact fun _ _ => fail.frame _ (by unfold event;omega)
    · exact fun _ _ => back.same _ (by unfold event;omega)
  have data : LocalCHash.Same m z (event i+8) 24 := by
    intro k hk
    rw [Nat.add_assoc]
    exact same _ (by omega)
  exact ⟨(same 0 (by decide)).trans old.tag,data.image.trans old.data⟩

theorem Finished.fixed (done : Finished v t u base a b c.key c.val) (fail : Denied v m t)
    {x k : Nat} (ok : x+k ≤ 864 ∨ (4384 ≤ x ∧ x+k ≤ 4400) ∨
      (6960 ≤ x ∧ x+k ≤ 6984) ∨ 8208 ≤ x) : Same m u x k := by
  intro j hj
  exact (done.frame _ (by unfold Kept;omega)).trans (fail.frame _ (by omega))

theorem failed (call : Call v m base a b c) (ins : c.insert = 1)
    (fail : Denied v m t) (done : Finished v t u base a b c.key c.val)
    (back : Returned v u z) : Failed v z base a b c := by
  have stay {x k : Nat} (ok : x+k ≤ 880 ∨ 884 ≤ x) : Same u z x k :=
    fun _ _ => back.same _ (by omega)
  have keep {x k : Nat} (ok : x+k ≤ 864 ∨ (4384 ≤ x ∧ x+k ≤ 4400) ∨
      (6960 ≤ x ∧ x+k ≤ 6984) ∨ 8208 ≤ x) : Same m z x k :=
    (done.fixed (c := c) fail ok).trans (stay (by omega))
  have tail {x k : Nat} (ok : 6992 ≤ x ∧ x+k ≤ 7048) : Same t z x k :=
    Same.trans (u := u) (fun _ _ => done.frame _ (by unfold Kept;omega)) (stay (by omega))
  have live := done.state.live
  rw [Nat.sub_self] at live
  have flag := call.flag
  have lookup := call.lookup
  rw [ins] at flag lookup
  refine ⟨done.state.s.after back.mapped,?_,?_,keepGrant call.spare (keep (by decide)),
    sameAnswer lookup (keep (by decide)),(keep (by decide)).wordAt flag,
    (tail (by decide)).wordAt fail.request,(tail (by decide)).wordAt fail.bucket,
    back.outside,(stay (by decide)).wordAt done.state.row,(keep (by decide)).wordAt call.total,
    (keep (by decide)).wordAt call.fields,(keep (by decide)).wordAt call.descriptors,
    (stay (by decide)).wordAt live,(stay (by decide)).wordAt done.state.serial,
    (stay (by decide)).wordAt done.state.drops,(stay (by decide)).wordAt done.state.tick,?_,?_⟩
  · exact fun j hj => (keep (x := 64) (k := 96) (by decide) j hj).trans (call.table j hj)
  · exact fun j hj => (keep (x := 256) (k := 608) (by decide) j hj).trans (call.owners j hj)
  · intro ne
    have obj := call.registry.left
    refine ⟨history (c := c) fail done back (obj.active ne).captured ?_,
      (done.keyGone ne).after back (obj.place.range ne).1⟩
    simp [count,used,ne]
    split <;> decide
  · intro ne
    have obj := call.registry.right
    refine ⟨history (c := c) fail done back (obj.active ne).captured ?_,
      (done.valGone ne).after back (obj.place.range ne).1⟩
    unfold count
    simp [used,ne]

run_cmd do
  checkNativeProofAxioms ``Gone.after
  checkNativeProofAxioms ``Gone.inaccessible
  checkNativeProofAxioms ``history
  checkNativeProofAxioms ``Finished.fixed
  checkNativeProofAxioms ``failed

end NativeProof.LocalCSecond
