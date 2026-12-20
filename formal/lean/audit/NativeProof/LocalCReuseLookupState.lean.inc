import LocalCReuseObject
import LocalCPrepareReport

/-!
Row two starts a new event journal even when the allocator returns
an old address. Recover the lookup argument from the new descriptor.
The lookup frame protects both payloads, descriptors, allocation
records, identities and journal entries at their actual locations.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Memory Visible Byte)
open LocalCPrepare (Static Mapped count used Same Answer block event clockAt)
open LocalCTransferLog (Clock)
open LocalCBucketEnd (initializedWord)
open LocalCRegrant (Counts)
open LocalCTest (word)

attribute [local irreducible] LocalCImages.scalar LocalCHash.selected LocalCDecision.data

variable {v : Visible} {m t : Memory} {ins base a b i s id dst : Nat} {key val xs : List Byte}

def secondClock (key val : List Byte) : Clock := ⟨2,count key val,false,false⟩

theorem secondAllowed (key val : List Byte) :
    LocalCGuardLog.Lookup (secondClock key val) true := by
  refine ⟨⟨rfl,by simp [secondClock],by simp [secondClock],?_⟩,by simp [secondClock],rfl,rfl⟩
  change count key val < 2^64
  unfold count used
  split <;> split <;> decide

theorem secondClockRead (row : word v m 6960 8 = some 2)
    (tick : word v m 888 8 = some (count key val)) (outside : word v m 880 4 = some 0) :
    clockAt m = secondClock key val := by
  unfold clockAt
  rw [(initializedWord row).2,(initializedWord tick).2,(initializedWord outside).2]
  rfl

theorem lookupInput (stat : Static v m) (flag : word v m 216 8 = some ins)
    (obj : Object v m 0 base a 6992 24 key) : LocalCEntry.Input v m a ins key := by
  have bound : a+key.length ≤ 8208 := by
    by_cases nil : key = []
    · rw [obj.place.null nil,nil]
      decide
    · exact (obj.place.range nil).2
  exact ⟨stat.pub (by decide),stat.space (by decide),flag,obj.header,obj.fields,obj.limit,by omega,
    obj.place.null,fun ne => Nat.le_trans (by decide) (obj.place.range ne).1,stat.pub bound,
    obj.bytes,obj.value⟩

structure Searched (v : Visible) (m t : Memory) (ins : Nat) (key : List Byte) : Prop where
  answer : Answer v t key 0 ins ins
  frame : ∀ j, (24 ≤ j ∧ j < 48) ∨ (64 ≤ j ∧ j < 160) ∨ (216 ≤ j ∧ j < 224) ∨
    240 ≤ j → t j = m j
  mapped : Mapped m t

theorem Searched.same (h : Searched v m t ins key) {n : Nat}
    (range : (24 ≤ a ∧ a+n ≤ 48) ∨ (64 ≤ a ∧ a+n ≤ 160) ∨
      (216 ≤ a ∧ a+n ≤ 224) ∨ 240 ≤ a) : Same m t a n :=
  fun _ _ => h.frame _ (by omega)

theorem Searched.keep (h : Searched v m t ins key) (obj : Object v m i s a id dst xs)
    (desc : dst = 24 ∨ dst = 7008) (ids : 240 ≤ id) : Object v t i s a id dst xs := by
  apply obj.keep (h.same (by omega)) (h.same (by omega))
  · intro j hj
    have ne : xs ≠ [] := by
      intro nil
      simp [nil] at hj
    have range := obj.place.range ne
    exact h.frame _ (by omega)
  · exact fun _ => ⟨h.same (by unfold block; omega),h.same (by unfold event; omega)⟩

theorem Searched.left (h : Searched v m t ins key) (obj : Object v m 0 base a 6992 24 key) :
    Object v t 0 base a 6992 24 key :=
  h.keep obj (by decide) (by decide)

theorem Searched.right (h : Searched v m t ins key)
    (obj : Object v m (used 0 key) (used base key) b 7000 7008 val) :
    Object v t (used 0 key) (used base key) b 7000 7008 val :=
  h.keep obj (by decide) (by decide)

theorem Searched.counts (h : Searched v m t ins key) (old : Counts v m i s) :
    Counts v t i s :=
  ⟨old.stat.after h.mapped,(h.same (by decide)).wordAt old.live,
   (h.same (by decide)).wordAt old.serial,(h.same (by decide)).wordAt old.tick⟩

run_cmd do
  checkNativeProofAxioms ``secondAllowed
  checkNativeProofAxioms ``secondClockRead
  checkNativeProofAxioms ``lookupInput
  checkNativeProofAxioms ``Searched.same
  checkNativeProofAxioms ``Searched.keep
  checkNativeProofAxioms ``Searched.left
  checkNativeProofAxioms ``Searched.right
  checkNativeProofAxioms ``Searched.counts

end NativeProof.LocalCReuse
