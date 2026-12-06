import TaggedWriter
import TaggedRows
namespace Norito.Release.TaggedWriteBytes
open TaggedRows SpanHeap TaggedWriter

def effects (h : Heap) (dst pos : W) (flag : Bool) (put : SpanWriter.Reply) (row : Nat) : SpanWriter.Reply :=
  let base := if row.testBit 2 then put.after else h
  let final := if row.testBit 3 then mark base (dst.toNat+pos.toNat) flag else base
  let cursor := if row%4=1 then pos+1 else if row%4=2 then put.next else 0
  ⟨decide (row%4 ≠ 0),cursor,final⟩

def observed (h : Heap) (dst cap pos src n : W) (layout : Fin 3) (flag optional : Bool) :=
  let sub := SpanWriter.machine h dst cap (pos+1) src n (decide (layout.val≠0))
  effects h dst pos flag sub (writeRow (decide (pos<cap)) (optional && !flag) (decide (n=0)) sub.ok)

private theorem table (h : Heap) (dst pos : W) (flag : Bool) (sub : SpanWriter.Reply)
    (room absent empty : Bool) (fail : sub.ok=false → sub.after=h) :
    effects h dst pos flag sub (writeRow room absent empty sub.ok) =
    (if room then
       if absent then (if empty then ⟨true,pos+1,mark h (dst.toNat+pos.toNat) flag⟩ else ⟨false,0,h⟩)
       else if sub.ok then ⟨true,sub.next,mark sub.after (dst.toNat+pos.toNat) flag⟩ else ⟨false,0,h⟩
     else ⟨false,0,h⟩) := by
  have bits : ∀ a b c d : Bool,
      let w := writeRow a b c d
      ((w.testBit 2,w.testBit 3,decide (w%4≠0),decide (w%4=1),decide (w%4=2)) =
      (a && !b,a && (if b then c else d),a && (if b then c else d),a && b && c,a && !b && d)) := by decide +kernel
  have wf := bits room absent empty sub.ok
  dsimp only at wf
  simp only [Prod.mk.injEq] at wf
  obtain ⟨call,store,tag,single,full⟩ := wf
  unfold effects
  have s : writeRow room absent empty sub.ok %4=1 ↔ (room && absent && empty)=true := by rw [←single,decide_eq_true_eq]
  have f : writeRow room absent empty sub.ok %4=2 ↔ (room && !absent && sub.ok)=true := by rw [←full,decide_eq_true_eq]
  simp only [call,store,tag,s,f]
  cases room <;> cases absent <;> cases empty <;> cases ok : sub.ok <;>
    first | rfl | simp [fail ok]

theorem linked (h : Heap) (dst cap pos src n : W) (layout : Fin 3) (flag opt : Bool)
    (mapped : dst.toNat+cap.toNat<2^64 ∧ src.toNat+n.toNat<2^64)
    (separate : src.toNat+n.toNat≤dst.toNat ∨ dst.toNat+cap.toNat≤src.toNat) :
    observed h dst cap pos src n layout flag opt = run h dst cap pos src n (decide (layout.val≠0)) flag opt := by
  let mode := decide (layout.val≠0)
  let sub := SpanWriter.machine h dst cap (pos+1) src n mode
  have fail : sub.ok=false → sub.after=h := fun miss =>
    ((SpanWriter.verified h dst cap (pos+1) src n mode mapped separate).2.2.1 miss).2
  change effects h dst pos flag sub (writeRow (decide (pos<cap)) (opt && !flag) (decide (n=0)) sub.ok) = _
  rw [table _ _ _ _ _ _ _ _ fail]
  simp only [run,decide_eq_true_eq]
  rfl

theorem unchanged (h : Heap) (dst cap pos src n : W) (mode flag opt : Bool)
    (mapped : dst.toNat+cap.toNat<2^64 ∧ src.toNat+n.toNat<2^64)
    (separate : src.toNat+n.toNat≤dst.toNat ∨ dst.toNat+cap.toNat≤src.toNat) :
    let r := run h dst cap pos src n mode flag opt
    (r.ok=false → r.next=0 ∧ r.after=h) ∧
    ∀ p, (p<dst.toNat+pos.toNat ∨ dst.toNat+r.next.toNat≤p) → r.after p=h p := by
  dsimp only
  unfold run
  split
  · rename_i room
    have small : pos.toNat < cap.toNat := room
    have limit := cap.isLt
    have next : (pos+1).toNat=pos.toNat+1 := BitVec.toNat_add_of_lt (by simp; omega)
    split
    · split
      · refine ⟨by simp,fun p outside => ?_⟩
        simp [mark,show p≠dst.toNat+pos.toNat by dsimp at outside;omega]
      · simp
    · let sub := SpanWriter.machine h dst cap (pos+1) src n mode
      dsimp only
      split
      · rename_i good
        change sub.ok=true at good
        have checked := SpanWriter.verified h dst cap (pos+1) src n mode mapped separate
        change SpanWriter.signedPost _ _ _ _ _ _ sub.ok ∧ _ ∧ _ ∧ _ ∧
          (∀ a, a<dst.toNat+(pos+1).toNat ∨ dst.toNat+sub.next.toNat≤a → sub.after a=h a) at checked
        obtain ⟨post,_,_,_,outside⟩ := checked
        rw [good] at post
        have upper : ((pos+1).toNat : Int) ≤ (sub.next.toNat : Int) := post.1.1.1.2.1
        refine ⟨by simp,fun p cut => ?_⟩
        change mark sub.after _ _ p=h p
        have off : p<dst.toNat+pos.toNat ∨ dst.toNat+sub.next.toNat≤p := cut
        simp only [mark,if_neg (show p≠dst.toNat+pos.toNat by omega)]
        apply outside; omega
      · simp
  · simp

theorem verified (h : Heap) (dst cap pos src n : W) (layout : Fin 3) (flag opt : Bool)
    (mapped : dst.toNat+cap.toNat<2^64 ∧ src.toNat+n.toNat<2^64)
    (separate : src.toNat+n.toNat≤dst.toNat ∨ dst.toNat+cap.toNat≤src.toNat) :
    let r := observed h dst cap pos src n layout flag opt
    let mode := decide (layout.val≠0)
    let old := view h dst cap
    let final := view r.after dst cap
    let input := view h src n
    (if opt then TaggedSigned.write_option old final input pos.toNat r.next.toNat mode flag r.ok else
      TaggedSigned.put_tagged old final input pos.toNat r.next.toNat mode flag r.ok ∧
      TaggedSigned.write_result old final input pos.toNat r.next.toNat mode flag r.ok) ∧
    (r.ok=false → r.next=0 ∧ r.after=h) ∧
    ∀ p, (p<dst.toNat+pos.toNat ∨ dst.toNat+r.next.toNat≤p) → r.after p=h p := by
  dsimp only
  rw [linked _ _ _ _ _ _ _ _ _ mapped separate]
  refine ⟨?_,unchanged _ _ _ _ _ _ _ _ _ mapped separate⟩
  cases opt with
  | true => exact publicOption _ _ _ _ _ _ _ _ mapped separate
  | false =>
    have fact := signed h dst cap pos src n (decide (layout.val≠0)) flag mapped separate
    exact ⟨fact,fact⟩

end Norito.Release.TaggedWriteBytes
