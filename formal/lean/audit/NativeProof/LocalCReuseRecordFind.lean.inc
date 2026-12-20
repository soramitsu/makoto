import LocalCReuseObject
import LocalCRecord

/-!
Resolve owner_of against the live registry after a new registration.
The slot is determined by the search. Its ID comes from the stored
serial, which may exceed the number of live slots. If both inputs
own memory the value search first rejects the current key pointer.
The earlier occupants of these addresses do not enter the lookup.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Memory Visible Byte)
open LocalCPrepare (Static count used block)
open LocalCRecord (find checkIndex address owner identity args fields Params)
open LocalCCandidate (metadata)
open LocalCTest (Read word Permutation val_three val_fetch val_loadWord)
open LocalCMove (Readable)

attribute [local irreducible] LocalCImages.scalar LocalCDecision.data

variable {v : Visible} {m : Memory} {n a b i s id dst base ins : Nat}
  {xs key val : List Byte}

theorem argumentsReady (o : Permutation) (s : Static v m) (flag : word v m 216 8 = some ins)
    (left : Readable m 24 24) (right : Readable m 7008 24) :
    (args o).val v m = some ⟨metadata m 24,ins,metadata m 7008⟩ := by
  have keyBytes := LocalCAggregate.publicBytes (s.pub (by decide)) left
  have valBytes := LocalCAggregate.publicBytes (s.pub (by decide)) right
  simp only [args,val_three,val_fetch,val_loadWord,flag,keyBytes,valBytes,
    Option.bind_some,Read.val,fields]

theorem findFirst (live : word v m 864 8 = some n) (first : 0 < n)
    (ptr : word v m (address 0) 8 = some a) :
    (find a 0 2).val v m = some (address 0) := by
  simp [find,checkIndex,Read.val_seq,val_loadWord,live,first,ptr,Read.val]

theorem findSecond (live : word v m 864 8 = some 2) (ne : a ≠ b)
    (first : word v m (address 0) 8 = some a)
    (second : word v m (address 1) 8 = some b) :
    (find b 0 2).val v m = some (address 1) := by
  simp [find,checkIndex,Read.val_seq,val_loadWord,live,first,second,ne,Read.val]

theorem ownerID (obj : Object v m i s a id dst xs)
    (search : xs ≠ [] → (find a 0 2).val v m = some (address i)) :
    (owner (metadata m dst)).val v m = some (idOf s xs) := by
  by_cases nil : xs = []
  · rw [obj.fields,obj.place.null nil,nil]
    rfl
  have len := List.length_pos_iff.mpr nil
  have reg := (obj.active nil).registered
  have size : word v m (address i+8) 8 = some xs.length := reg.size
  have num : word v m (address i+16) 8 = some (s+1) := reg.identity
  rw [obj.fields,idOf,if_neg nil,owner,if_neg (Nat.ne_of_gt len),Read.val_seq,search nil]
  simp [identity,Read.val_seq,val_loadWord,size,obj.limit,num]

theorem ownerIDs (live : word v m 864 8 = some (count key val))
    (drops : word v m 6984 8 = some 0) (plan : Plan a b key val)
    (left : Object v m 0 base a 6992 24 key)
    (right : Object v m (used 0 key) (used base key) b 7000 7008 val) :
    (LocalCRecord.key (metadata m 24)).val v m = some (idOf base key) ∧
    (owner (metadata m 7008)).val v m = some (idOf (used base key) val) := by
  have first : (owner (metadata m 24)).val v m = some (idOf base key) := by
    apply ownerID left
    intro ne
    apply findFirst live _ (left.active ne).registered.pointer
    unfold count used
    rw [if_neg ne]
    split <;> decide
  constructor
  · simp [LocalCRecord.key,Read.val_seq,val_loadWord,drops,first]
  apply ownerID right
  intro nonempty
  have valPtr := (right.active nonempty).registered.pointer
  by_cases nil : key = []
  · rw [count,used,if_neg nonempty,used,if_pos nil] at live
    rw [used,if_pos nil] at valPtr ⊢
    exact findFirst live (by decide) valPtr
  have ne : a ≠ b := by
    have k := List.length_pos_iff.mpr nil
    have x := List.length_pos_iff.mpr nonempty
    have apart := plan.apart
    omega
  rw [count,used,if_neg nonempty,used,if_neg nil] at live
  rw [used,if_neg nil] at valPtr ⊢
  exact findSecond live ne (left.active nil).registered.pointer valPtr

run_cmd do
  checkNativeProofAxioms ``argumentsReady
  checkNativeProofAxioms ``findFirst
  checkNativeProofAxioms ``findSecond
  checkNativeProofAxioms ``ownerID
  checkNativeProofAxioms ``ownerIDs

end NativeProof.LocalCReuse
