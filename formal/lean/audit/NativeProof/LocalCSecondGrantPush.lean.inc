import LocalCSecondGrant
import LocalCEntryAppend
import LocalCReuseObject

/-!
Once the pair has been copied into the grant, the allocation
register, event and incoming arguments are still available. Only
the addressed table cell and 48-byte pair are added to the writes.
-/
namespace NativeProof.LocalCSecondGrant
open LocalCFrame (Visible Memory Byte Cell window inside)
open LocalCPrepare (Mapped Same block event image count used Untouched)
open LocalCEntry (Written Words)
open LocalCRegrant (Counts Registered Captured)
open LocalCReuse (Object)
open LocalCTest (word)

structure Pushed (v : Visible) (m t : Memory) (i s a : Nat) (bs : List Byte) : Prop where
  counts : Counts v t (i+1) (s+1)
  registered : Registered v t i s 8208 48
  recorded : Captured t i s 8208 48
  header : window t ⟨block i,36⟩ = (image 8208 48 (s+1)).map Cell.byte
  id : word v t 7040 8 = some (s+1)
  request : word v t 7032 8 = some 48
  words : Words v t a 8208 1
  bytes : window t ⟨8208,bs.length⟩ = bs.map Cell.byte
  map : Mapped m t
  frame : ∀ j, Untouched i j → (j < 7032 ∨ 7048 ≤ j) → (j < 8208 ∨ 8256 ≤ j) →
    (j < a ∨ a+24 ≤ j) → t j = m j

variable {v : Visible} {m u t : Memory} {i s a ptr base id dst n : Nat}
  {key val bs xs : List Byte}

theorem afterPush (grant : Success v m u i s) (idx : i ≤ 2)
    (bound : 64 ≤ a ∧ a+24 ≤ 160) (child : Written v u t a 8208 8208 bs)
    (width : bs.length = 48) : Pushed v m t i s a bs := by
  have keep {b k : Nat} (lo : 160 ≤ b) (hi : b+k ≤ 8208) : Same u t b k := by
    intro j hj
    apply child.frame <;> simp only [inside] <;> omega
  have blk : Same u t (block i) 36 := keep (by unfold block;omega) (by unfold block;omega)
  have log : Same u t (event i) 32 := keep (by unfold event;omega) (by unfold event;omega)
  refine ⟨⟨grant.counts.stat.after child.map,(keep (by decide) (by decide)).wordAt grant.counts.live,
    (keep (by decide) (by decide)).wordAt grant.counts.serial,
    (keep (by decide) (by decide)).wordAt grant.counts.tick⟩,
    keepBlock grant.registered blk,keepEvent grant.recorded log,
    (LocalCHash.Same.image blk).trans grant.header,(keep (by decide) (by decide)).wordAt grant.id,
    (keep (by decide) (by decide)).wordAt grant.request,child.words,child.bytes,
    grant.map.trans child.map,?_⟩
  intro j ok req away head
  rw [child.frame _ (by simp only [inside];omega) (by simp only [inside];omega)]
  exact grant.frame j ok req away

theorem Pushed.argument (h : Pushed v m t n s a bs) (limit : n ≤ 2)
    (bound : 64 ≤ a ∧ a+24 ≤ 160) (loc : dst = 24 ∨ dst = 7008)
    (ids : id = 6992 ∨ id = 7000) (active : xs ≠ [] → i < n)
    (obj : Object v m i base ptr id dst xs) :
    Object v t i base ptr id dst xs := by
  apply obj.keep
  · intro j hj
    apply h.frame
    · unfold Untouched block event; omega
    all_goals omega
  · intro j hj
    apply h.frame
    · unfold Untouched block event; omega
    all_goals omega
  · intro j hj
    have ne : xs ≠ [] := by intro nil; simp [nil] at hj
    have range := obj.place.range ne
    apply h.frame
    · unfold Untouched block event; omega
    all_goals omega
  · intro ne
    have old := active ne
    constructor <;> intro j hj <;> apply h.frame <;>
      simp only [Untouched,block,event] <;> omega

theorem Pushed.left (h : Pushed v m t (count key val) s a bs)
    (bound : 64 ≤ a ∧ a+24 ≤ 160) (obj : Object v m 0 base ptr 6992 24 key) :
    Object v t 0 base ptr 6992 24 key := by
  apply h.argument _ bound (by decide) (by decide) _ obj
  · cases key <;> cases val <;> simp [count,used]
  · intro ne
    unfold count used
    rw [if_neg ne]
    split <;> decide

theorem Pushed.right (h : Pushed v m t (count key val) s a bs)
    (bound : 64 ≤ a ∧ a+24 ≤ 160)
    (obj : Object v m (used 0 key) (used base key) ptr 7000 7008 val) :
    Object v t (used 0 key) (used base key) ptr 7000 7008 val := by
  apply h.argument _ bound (by decide) (by decide) _ obj
  · cases key <;> cases val <;> simp [count,used]
  · intro ne
    change used 0 key < if val = [] then used 0 key else used 0 key + 1
    rw [if_neg ne]
    omega

run_cmd do
  checkNativeProofAxioms ``afterPush
  checkNativeProofAxioms ``Pushed.argument
  checkNativeProofAxioms ``Pushed.left
  checkNativeProofAxioms ``Pushed.right

end NativeProof.LocalCSecondGrant
