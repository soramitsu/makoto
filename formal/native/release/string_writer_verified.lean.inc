import Utf8Callers
import SpanWriter
import StringSigned

namespace Norito.Release.StringWriter
open Norito.Release.Utf8Callers Norito.Release.SpanHeap
open MakotoPkg.m_payload MakotoPkg.m_simdutf8
set_option maxHeartbeats 2000000
noncomputable section
open Classical

def selected (heap : Heap) (r : SpanWriter.Reply) (valid : Bool) : SpanWriter.Reply :=
  if valid then r else ⟨false,0,heap⟩

private theorem assemble (heap : Heap) (dst cap pos src n : BitVec 64) (layout : Fin 3) (r : SpanWriter.Reply) (v : Bool)
    (exec : Utf8Dispatch.Run (Utf8Complete.memory heap src n) 0 n.toNat v)
    (post : SpanWriter.signedPost (view heap dst cap) (view r.after dst cap) (view heap src n)
      pos.toNat r.next.toNat (decide (layout.val≠0)) r.ok)
    (failure : r.ok=false → r.next=0 ∧ r.after=heap)
    (outside : ∀ a, (a<dst.toNat+pos.toNat ∨ dst.toNat+r.next.toNat≤a) → r.after a=heap a) :
    let a := selected heap r v
    writeReply (writeRow layout r.ok v) r.next = ((if a.ok then (1 : BitVec 64) else 0) ++ a.next) ∧
    (if (writeRow layout r.ok v).testBit 1 then r.after else heap) = a.after ∧
    StringSigned.writePost (view heap dst cap) (view a.after dst cap) (view heap src n)
      pos.toNat a.next.toNat (decide (layout.val≠0)) a.ok ∧
    (a.ok=false → a.next=0 ∧ a.after=heap) ∧
    ∀ p, (p<dst.toNat+pos.toNat ∨ dst.toNat+a.next.toNat≤p) → a.after p=heap p := by
  dsimp only
  have abi := writePhysical heap r.after src n r.next layout r.ok v exec
  have checked := Utf8Dispatch.returned exec (Utf8Complete.sourceLanguage _)
  change v=true ↔ sf_accepts (view heap src n) 0 n.toNat at checked
  have sz := size heap src n
  have tag := abi.2.2.1
  have mem := abi.2.2.2
  change writeReply _ _ = (if sf_accepts (view heap src n) 0 n.toNat ∧ _ then _ else 0) at tag
  change (if _ then _ else _) = (if sf_accepts (view heap src n) 0 n.toNat then _ else _) at mem
  cases v with
  | false =>
    have rejected : ¬sf_accepts (view heap src n) 0 n.toNat := by simp at checked;exact checked
    simp only [rejected,false_and,if_false] at tag mem
    refine ⟨?_,mem,?_,by simp [selected],by simp [selected]⟩
    · rw [tag];change (0 : BitVec 128) = (0 : BitVec 64) ++ (0 : BitVec 64); decide
    · exact ⟨rfl,Or.inl (sz ▸ rejected)⟩
  | true =>
    have accepted := checked.mp rfl
    simp only [accepted,true_and,if_true] at tag mem
    simp only [selected,if_true]
    refine ⟨?_,mem,?_,failure,outside⟩
    · cases present : r.ok
      · have zero := (failure present).1
        rw [zero];change writeReply _ 0 = (0 : BitVec 64) ++ (0 : BitVec 64)
        rw [show (0 : BitVec 64) ++ (0 : BitVec 64) = (0 : BitVec 128) by decide]
        simpa only [present,zero,Bool.false_eq_true,if_false] using tag
      · simpa [present] using tag
    · cases present : r.ok
      · rw [present] at post
        exact ⟨post.1,Or.inr post.2⟩
      · rw [present] at post
        exact ⟨⟨post.1,sz ▸ accepted⟩,post.2⟩


theorem verified (heap : Heap) (dst cap pos src n : BitVec 64) (layout : Fin 3)
    (mapped : dst.toNat+cap.toNat<2^64 ∧ src.toNat+n.toNat<2^64)
    (separate : src.toNat+n.toNat≤dst.toNat ∨ dst.toNat+cap.toNat≤src.toNat) {v : Bool}
    (exec : Utf8Dispatch.Run (Utf8Complete.memory heap src n) 0 n.toNat v) :
    let mode := decide (layout.val≠0)
    let put := SpanWriter.machine heap dst cap pos src n mode
    let r := selected heap put v
    let row := writeRow layout put.ok v
    writeReply row put.next = ((if r.ok then (1 : BitVec 64) else 0) ++ r.next) ∧
    (if row.testBit 1 then put.after else heap) = r.after ∧
    StringSigned.writePost (view heap dst cap) (view r.after dst cap) (view heap src n)
      pos.toNat r.next.toNat mode r.ok ∧
    (r.ok=false → r.next=0 ∧ r.after=heap) ∧
    ∀ a, (a<dst.toNat+pos.toNat ∨ dst.toNat+r.next.toNat≤a) → r.after a=heap a := by
  obtain ⟨post,_,failure,_,outside⟩ := SpanWriter.verified heap dst cap pos src n (decide (layout.val≠0)) mapped separate
  exact assemble heap dst cap pos src n layout _ v exec post failure outside

end
end Norito.Release.StringWriter
