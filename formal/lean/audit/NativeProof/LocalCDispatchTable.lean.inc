import LocalCDispatch
import LocalCEntryWrites

/-!
Recover both vectors from the newly written 48-byte bucket and relate
them to the original input objects. Their payloads still live in the
two input allocations. No fresh copy of either byte sequence, external
payload hypothesis, or separate model of the table contents is needed.
-/
namespace NativeProof.LocalCDispatch
open LocalCFrame (Visible Memory Byte Cell window)
open LocalCPrepare (Object Static address used heap)
open LocalCMove (Public)
open LocalCTableInit (Zero zeroReadable)
open LocalCEntry (Resident Words Bucket All Available cell chain zeroFields)
open LocalCDecision (data)
open LocalCHash (bucket)
open LocalCInput (descriptor Write)

variable {v : Visible} {t : Memory} {a i j d id : Nat} {key val bs : List Byte}

theorem separate {xs ys : List Byte}
    (bytes : window t ⟨a,(xs ++ ys).length⟩ = (xs ++ ys).map Cell.byte) :
    window t ⟨a,xs.length⟩ = xs.map Cell.byte ∧
    window t ⟨a+xs.length,ys.length⟩ = ys.map Cell.byte := by
  have left : window t ⟨a,xs.length⟩ =
      (window t ⟨a,(xs ++ ys).length⟩).take xs.length := by
    apply List.ext_getElem
    · simp [window]
    · intro j _ _
      simp [window]
  have right : window t ⟨a+xs.length,ys.length⟩ =
      (window t ⟨a,(xs ++ ys).length⟩).drop xs.length := by
    apply List.ext_getElem
    · simp [window]
    · intro j _ _
      simp [window,Nat.add_assoc]
  rw [left,right,bytes,List.map_append]
  simp

theorem resident (s : Static v t) (index : i ≤ 1) (obj : Object v t i a bs)
    (pub : Public v d 24)
    (bytes : window t ⟨d,(descriptor (address i bs) bs.length).length⟩ =
      (descriptor (address i bs) bs.length).map Cell.byte) :
    Resident v t d ∧ data t d = bs := by
  have size := obj.limit
  have bound : address i bs + bs.length ≤ 8208 := by
    unfold address heap
    split <;> omega
  have w : Write t t d (descriptor (address i bs) bs.length) := ⟨bytes,fun _ _ => rfl⟩
  obtain ⟨live,fields⟩ := w.header (by omega) (by omega)
  refine ⟨⟨pub,live,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [fields]; exact size
  · rw [fields]
  · rw [fields]
    change 864 ≤ address i bs ∨ (address i bs = 0 ∧ bs.length = 0)
    unfold address heap
    split
    · rename_i empty
      simp [empty]
    · omega
  · rw [fields]; change address i bs + bs.length < 2^64; omega
  · rw [fields]; exact s.pub bound
  · rw [fields]; exact obj.bytes
  · rw [data,fields,← obj.fields]
    exact obj.value

theorem stored (s : Static v t) (left : Object v t 0 24 key)
    (right : Object v t (used 0 key) 7008 val) (pub : Public v 8208 48)
    (pairBytes : window t ⟨8208,48⟩ = (pair key val).map Cell.byte) :
    Resident v t 8208 ∧ Resident v t 8232 ∧ data t 8208 = key ∧ data t 8232 = val := by
  rw [← width key val,pair] at pairBytes
  obtain ⟨k,w⟩ := separate pairBytes
  rw [LocalCInput.width (address 0 key) key.length] at w
  have kp : Public v 8208 24 := fun j hj => pub j (by omega)
  have vp : Public v 8232 24 := by
    intro j hj
    rw [show 8232 + j = 8208 + (24+j) by omega]
    exact pub _ (by omega)
  obtain ⟨kr,kb⟩ := resident s (by decide) left kp k
  obtain ⟨vr,vb⟩ := resident s (by unfold used; split <;> decide) right vp w
  exact ⟨kr,vr,kb,vb⟩

attribute [local irreducible] LocalCImages.scalar LocalCDecision.data

theorem vacant (v : Visible) (table : Zero t (cell i) 24) (owner : Zero t (chain i) 24) :
    Bucket v t i ∧ LocalCEntry.image t i = ⟨0,0,0⟩ := by
  have zero : LocalCEntry.image t i = ⟨0,0,0⟩ := zeroFields table
  refine ⟨⟨zeroReadable table,zeroReadable owner,?_,?_,?_,?_,?_,?_,?_,?_⟩,zero⟩
  all_goals simp only [zero,zeroFields owner]
  all_goals first | decide | intro j hj; exact (Nat.not_lt_zero j hj).elim

theorem occupied (residentKey : Resident v t 8208)
    (table : Words v t (cell i) 8208 1) (owner : Words v t (chain i) id 1) :
    Bucket v t i := by
  have head : LocalCEntry.image t i = ⟨8208,1,1⟩ := table.fields
  refine ⟨table.live,owner.live,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [head,owner.fields]
  · rw [head,owner.fields]
  · rw [head]; decide
  · rw [head]; decide
  · rw [head]; decide
  · rw [head]; decide
  · rw [head]; decide
  intro j hj
  rw [head] at hj
  have eq : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
  rw [eq,LocalCEntry.address,head]
  exact residentKey

theorem populated (s : Static v t) (left : Object v t 0 24 key)
    (right : Object v t (used 0 key) 7008 val) (pub : Public v 8208 48)
    (pairBytes : window t ⟨8208,48⟩ = (pair key val).map Cell.byte)
    (table : Words v t (cell (bucket key).val) 8208 1)
    (owner : Words v t (chain (bucket key).val) id 1)
    (others : ∀ i, i < 4 → i ≠ (bucket key).val → Zero t (cell i) 24 ∧ Zero t (chain i) 24) :
    All v t ∧ (∀ flag bs, Available t flag bs) ∧ data t 8208 = key ∧ data t 8232 = val := by
  obtain ⟨residentKey,_,storedKey,storedVal⟩ := stored s left right pub pairBytes
  have rest := fun i pos ne => vacant v (others i pos ne).1 (others i pos ne).2
  refine ⟨?_,?_,storedKey,storedVal⟩
  · intro i pos
    by_cases eq : i = (bucket key).val
    · rw [eq]; exact occupied residentKey table owner
    · exact (rest i pos eq).1
  intro flag bs
  have cap : (LocalCEntry.image t (bucket bs).val).cap ≤ 1 := by
    by_cases eq : (bucket bs).val = (bucket key).val
    · rw [eq,LocalCEntry.image,table.fields]; exact Nat.le_refl 1
    · rw [(rest _ (bucket bs).isLt eq).2]; decide
  intro _ _ large
  exact (Nat.not_lt_of_le (Nat.le_trans cap (by decide)) large).elim

run_cmd do
  checkNativeProofAxioms ``separate
  checkNativeProofAxioms ``resident
  checkNativeProofAxioms ``stored
  checkNativeProofAxioms ``vacant
  checkNativeProofAxioms ``occupied
  checkNativeProofAxioms ``populated

end NativeProof.LocalCDispatch
