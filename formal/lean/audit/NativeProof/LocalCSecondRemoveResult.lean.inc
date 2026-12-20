import LocalCSecondRemoveRelease

/-!
A miss leaves no live object and keeps every table and owner byte.
The allocation and release records agree on serial, pointer and size.
An empty query changes no byte after the caller clears inside.
-/
namespace NativeProof.LocalCSecond.Remove
open LocalCFrame (Visible Memory Byte evaluate)
open LocalCPrepare (Static Same Answer used clockAt event)
open LocalCRegrant (Captured)
open LocalCTransferLog (Clock)
open LocalCTableInit (Zero)
open LocalCBucketEnd (initializedWord)
open LocalCTest (word)

def finalClock (key : List Byte) : Clock := ⟨2,2 * used 0 key,false,false⟩

structure Result (v : Visible) (m z : Memory) (base a : Nat) (key : List Byte) : Prop where
  stat : Static v z
  live : word v z 864 8 = some 0
  serial : word v z 872 8 = some (base + used 0 key)
  drops : word v z 6984 8 = some (used 0 key)
  tick : word v z 888 8 = some (2 * used 0 key)
  outside : word v z 880 4 = some 0
  row : word v z 6960 8 = some 2
  req : word v z 7032 8 = some 0
  bucket : word v z 7040 8 = some 0
  flag : word v z 216 8 = some 0
  answer : Answer v z key 0 0 0
  fields : word v z 4384 8 = some 0
  descriptors : word v z 4392 8 = some 0
  spare : LocalCAppend.Spare v z
  table : Zero z 64 96
  owners : Zero z 256 608
  captured : key ≠ [] → Captured z 0 base a key.length
  gone : key ≠ [] → Logged z a key.length 0 1 base 0 ∧
    (∀ j, j < key.length → z (a+j) = .freed) ∧ evaluate z (.release a key.length) = none
  empty : key = [] → ∀ j, j < 880 ∨ 884 ≤ j → z j = m j
  frame : ∀ j, Kept a key.length j → j < 880 ∨ 884 ≤ j → z j = m j

variable {v : Visible} {m u z : Memory} {base a b rows r : Nat} {key : List Byte}

theorem result (s : Returned v m u base a b rows r key) (done : Dropped v u z base a key) :
    Result v m z base a key := by
  have obj : LocalCReuse.Object v u 0 base a 6992 24 key := s.ready.registry.left
  have addr : a + key.length = 0 ∨ 8192 ≤ a ∧ a + key.length ≤ 8208 := by
    by_cases nil : key = []
    · left
      rw [obj.place.null nil,nil]
      rfl
    exact .inr (obj.place.range nil)
  have same {x n : Nat} (ok : x+n ≤ 864 ∨ (872 ≤ x ∧ x+n ≤ 888) ∨
      (932 ≤ x ∧ x+n ≤ 4432) ∨ (4464 ≤ x ∧ x+n ≤ 6984) ∨
      (6992 ≤ x ∧ x+n ≤ 7048) ∨ 8208 ≤ x) : Same u z x n := by
    intro j hj
    apply done.frame
    unfold Kept
    omega
  refine ⟨done.stat,done.live,(same (by decide)).wordAt s.ready.registry.ids.counts.serial,
    done.drops,done.tick,(same (by decide)).wordAt s.ready.outside,(same (by decide)).wordAt s.ready.row,
    (same (by decide)).wordAt s.req,(same (by decide)).wordAt s.bucket,
    (same (by decide)).wordAt s.ready.flag,LocalCAppend.sameAnswer s.answer (same (by decide)),
    (same (by decide)).wordAt s.ready.fields,(same (by decide)).wordAt s.ready.descriptors,
    LocalCAppend.keepGrant s.ready.spare (same (by decide)),?_,?_,?_,done.gone,?_,
    fun j kept out => (done.frame j kept).trans (s.frame j out)⟩
  · exact fun j hj => (same (x := 64) (n := 96) (by decide) j hj).trans (s.ready.table j hj)
  · exact fun j hj => (same (x := 256) (n := 608) (by decide) j hj).trans (s.ready.owners j hj)
  · intro ne
    have old := (obj.active ne).captured
    have data : LocalCHash.Same u z (event 0+8) 24 := same (by decide)
    exact ⟨(same (x := event 0) (n := 32) (by decide) 0 (by decide)).trans old.tag,
      data.image.trans old.data⟩
  · intro nil
    rw [done.empty nil]
    exact s.frame

theorem Result.clock (s : Result v m z base a key) : clockAt z = finalClock key := by
  unfold clockAt
  rw [(initializedWord s.row).2,(initializedWord s.tick).2,(initializedWord s.outside).2]
  rfl

run_cmd do
  checkNativeProofAxioms ``result
  checkNativeProofAxioms ``Result.clock

end NativeProof.LocalCSecond.Remove
