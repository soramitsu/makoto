import SpanWriter
import TaggedSigned
namespace Norito.Release.TaggedWriter
open SpanHeap Makoto.Seq MakotoPkg.m_payload

def mark (h : Heap) (pos : Nat) (flag : Bool) : Heap :=
  fun i => if i=pos then BitVec.ofNat 8 flag.toNat else h i

theorem inputUnchanged (h : Heap) (dst cap pos src n : W) (flag : Bool) (room : pos < cap)
    (separate : src.toNat+n.toNat ≤ dst.toNat ∨ dst.toNat+cap.toNat ≤ src.toNat) :
    view (mark h (dst.toNat+pos.toNat) flag) src n = view h src n := by
  apply Makoto.Seq.ext (by simp [size])
  intro i nonneg inside
  rw [size] at inside
  rw [←Int.toNat_of_nonneg nonneg,observed _ _ _ _ (by omega),observed _ _ _ _ (by omega)]
  have small : pos.toNat < cap.toNat := room
  simp [mark,show src.toNat+i.toNat ≠ dst.toNat+pos.toNat by omega]

theorem wroteTag (h : Heap) (dst cap pos : W) (flag : Bool) (room : pos < cap) :
    sf_wrote (view h dst cap) (view (mark h (dst.toNat+pos.toNat) flag) dst cap)
      pos.toNat (pos.toNat+1 : Nat) := by
  have small : pos.toNat<cap.toNat := room
  unfold sf_wrote
  rw [size,size]
  refine ⟨⟨⟨by omega,by omega,by omega⟩,rfl⟩,?_⟩
  intro i lim other
  rw [←Int.toNat_of_nonneg lim.1,observed _ _ _ _ (by omega),observed _ _ _ _ (by omega)]
  simp [mark,show i.toNat ≠ pos.toNat by omega]

private theorem combine {a b c : List Int} {p q r : Int} (first : sf_wrote a b p q)
    (second : sf_wrote b c q r) : sf_wrote a c p r := by
  obtain ⟨⟨⟨lo,pq,_⟩,ab⟩,fa⟩ := first
  obtain ⟨⟨⟨_,qr,hi⟩,bc⟩,fb⟩ := second
  refine ⟨⟨⟨lo,by omega,hi⟩,ab.trans bc⟩,?_⟩
  intro i range ext_
  exact (fb i (by omega) (by omega)).trans (fa i range (by omega))

private theorem markedByte (h : Heap) (dst cap pos : W) (flag : Bool) (room : pos < cap) :
    get (view (mark h (dst.toNat+pos.toNat) flag) dst cap) pos.toNat = (if flag then 1 else 0 : Int) := by
  rw [observed _ _ _ _ room]
  cases flag <;> simp [mark]

private theorem commute (h : Heap) (tag dst src w n : Nat) (digit : Nat → Byte) (flag : Bool)
    (below : tag<dst) (apart : tag<src ∨ src+n≤tag) :
    write (mark h tag flag) dst src w n digit = mark (write h dst src w n digit) tag flag := by
  funext i
  by_cases eq : i=tag
  · subst i
    simp [write,put,mark,show ¬(dst+w≤tag ∧ tag<dst+w+n) by omega,show ¬(dst≤tag ∧ tag<dst+w) by omega]
  · by_cases copied : dst+w≤i ∧ i<dst+w+n
    · have dis : src+(i-(dst+w)) ≠ tag := by omega
      simp [write,put,copied,mark,eq,dis]
    · simp [write,put,mark,eq,copied]

/-- On a successful span call the indexed STRB runs after memcpy and prefix stores. -/
def run (h : Heap) (dst cap pos src n : W) (mode flag optional : Bool) : SpanWriter.Reply :=
  if pos<cap then
    if optional && !flag then
      if n=0 then ⟨true,pos+1,mark h (dst.toNat+pos.toNat) flag⟩ else ⟨false,0,h⟩
    else
      let sub := SpanWriter.machine h dst cap (pos+1) src n mode
      if sub.ok then ⟨true,sub.next,mark sub.after (dst.toNat+pos.toNat) flag⟩ else ⟨false,0,h⟩
  else ⟨false,0,h⟩

private theorem fieldNonneg (mode : Bool) (h : Heap) (src n : W) :
    0 ≤ sf_field_size mode (len (view h src n)) := by
  rw [size]
  cases mode <;> simp [sf_field_size,SpanPrefix.groups_source] <;> omega

theorem signed (h : Heap) (dst cap pos src n : W) (mode flag : Bool)
    (mapped : dst.toNat+cap.toNat<2^64 ∧ src.toNat+n.toNat<2^64)
    (separate : src.toNat+n.toNat≤dst.toNat ∨ dst.toNat+cap.toNat≤src.toNat) :
    let r := run h dst cap pos src n mode flag false
    TaggedSigned.put_tagged (view h dst cap) (view r.after dst cap) (view h src n)
        pos.toNat r.next.toNat mode flag r.ok := by
  dsimp only
  by_cases room : pos<cap
  · have bound : pos.toNat<cap.toNat := room
    have small := cap.isLt
    have next : (pos+1).toNat=pos.toNat+1 := BitVec.toNat_add_of_lt (by simp; omega)
    let addr := dst.toNat+pos.toNat
    let marked := mark h addr flag
    let sub := SpanWriter.machine h dst cap (pos+1) src n mode
    let pre := SpanWriter.machine marked dst cap (pos+1) src n mode
    have yes : pre.ok=sub.ok := by simp only [pre,sub,SpanWriter.machine]; split <;> rfl
    have cursor : pre.next=sub.next := by simp only [pre,sub,SpanWriter.machine]; split <;> rfl
    have sameInput := inputUnchanged h dst cap pos src n flag room separate
    have checked := (SpanWriter.verified marked dst cap (pos+1) src n mode mapped separate).1
    change SpanWriter.signedPost (view marked dst cap) (view pre.after dst cap) (view marked src n)
      (pos+1).toNat pre.next.toNat mode pre.ok at checked
    rw [show view marked src n=view h src n from sameInput,next,yes,cursor] at checked
    simp only [run,room,if_true,Bool.false_and,Bool.false_eq_true,if_false]
    let answer : SpanWriter.Reply := if sub.ok then ⟨true,sub.next,mark sub.after addr flag⟩ else ⟨false,0,h⟩
    change TaggedSigned.put_tagged _ (view answer.after dst cap) _ _ answer.next.toNat _ _ answer.ok
    dsimp only [answer]
    cases good : sub.ok with
    | false =>
      rw [good] at checked
      have unchanged := (SpanWriter.verified marked dst cap (pos+1) src n mode mapped separate).2.2.1 (yes.trans good)
      change pre.next = 0 ∧ pre.after = marked at unchanged
      rw [unchanged.2] at checked
      simp [TaggedSigned.put_tagged,SpanWriter.signedPost,size] at checked ⊢
      exact checked
    | true =>
      rw [good] at checked
      change sf_wrote _ (view pre.after dst cap) _ _ ∧ sf_bytes_after_prefix _ _ _ _ _ at checked
      have equiv : pre.after=mark sub.after addr flag := by
        simp only [pre,sub,SpanWriter.machine]
        split
        · apply commute
          · dsimp [addr]; omega
          · dsimp [addr]; omega
        · rfl
      simp only [if_true,TaggedSigned.put_tagged]
      rw [←equiv]
      have prior := wroteTag h dst cap pos flag room
      have byte := markedByte h dst cap pos flag room
      have nextOK := checked.1.1.1.2.1
      have outside := checked.1.2 pos.toNat (by rw [size]; omega) (by omega)
      exact ⟨⟨⟨combine prior checked.1,by omega⟩,outside.trans byte⟩,checked.2⟩
  · have outside : cap.toNat≤pos.toNat := by change ¬pos.toNat<cap.toNat at room; omega
    have nonneg := fieldNonneg mode h src n
    simp only [run,if_neg room,TaggedSigned.put_tagged,Bool.false_eq_true,if_false,true_and]
    simp only [size] at nonneg ⊢
    omega

theorem publicOption (h : Heap) (dst cap pos src n : W) (mode flag : Bool)
    (mapped : dst.toNat+cap.toNat<2^64 ∧ src.toNat+n.toNat<2^64)
    (separate : src.toNat+n.toNat≤dst.toNat ∨ dst.toNat+cap.toNat≤src.toNat) :
    let r := run h dst cap pos src n mode flag true
    TaggedSigned.write_option (view h dst cap) (view r.after dst cap) (view h src n)
        pos.toNat r.next.toNat mode flag r.ok := by
  dsimp only
  cases flag with
  | true =>
    have original := signed h dst cap pos src n mode true mapped separate
    dsimp only at original
    have same : run h dst cap pos src n mode true true = run h dst cap pos src n mode true false := by simp [run]
    rw [same]
    cases eq : (run h dst cap pos src n mode true false).ok <;>
      simpa [eq,TaggedSigned.write_option,TaggedSigned.put_tagged] using original
  | false =>
    by_cases room : pos<cap
    · have small : pos.toNat<cap.toNat := room
      have max := cap.isLt
      have next : (pos+1).toNat=pos.toNat+1 := BitVec.toNat_add_of_lt (by simp; omega)
      by_cases empty : n=0
      · simp only [run,if_pos room,Bool.not_false,Bool.and_self,if_true,if_pos empty,TaggedSigned.write_option,
          Bool.false_eq_true,if_false,next]
        exact ⟨⟨⟨wroteTag h dst cap pos false room,by omega⟩,markedByte _ _ _ _ _ room⟩,
          by simp [size,empty]⟩
      · have nz : n.toNat≠0 := by intro zero;apply empty;exact BitVec.eq_of_toNat_eq zero
        simp only [run,if_pos room,Bool.not_false,Bool.and_self,if_true,if_neg empty,TaggedSigned.write_option,
          Bool.false_eq_true,if_false,size]
        exact ⟨trivial,Or.inl (by omega)⟩
    · have bound : cap.toNat≤pos.toNat := by change ¬pos.toNat<cap.toNat at room; omega
      simp [run,room,TaggedSigned.write_option,size,bound]

end Norito.Release.TaggedWriter
