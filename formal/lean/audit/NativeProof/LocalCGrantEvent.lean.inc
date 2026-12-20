import LocalCPrepareFresh

/-!
The first bucket allocation appends a new block after the key and
optional value. Its address and width differ from the small input
slots. Reuse the same C trees, including all three reads of b in
capture_event. Preserve the named event fields and leave padding alone.
-/
namespace NativeProof.LocalCGrant
open LocalCFrame (Memory Visible Cell inside window)
open LocalCEvaluation (Policy)
open LocalCPrepare (Run Same Static Mapped block event fields capture push
  image size pushInserts putRun mapped bumped)
open LocalCMove (Readable)
open LocalCInput (Write putInserts)
open LocalCHash (load)
open LocalCTest (word)

structure Block (v : Visible) (m : Memory) (i : Nat) : Prop where
  pointer : word v m (block i) 8 = some 8208
  width : word v m (block i+8) 8 = some 48
  identity : word v m (block i+16) 8 = some (i+1)

structure Recorded (m : Memory) (i : Nat) : Prop where
  tag : m (event i) = .byte 65
  data : window m ⟨event i+8,24⟩ = (fields (i+1) 8208 48).map Cell.byte

variable {m u t : Memory} {v : Visible} {i : Nat}

theorem Block.keep (b : Block v m i) (same : Same m u (block i) 24) : Block v u i := by
  have atOff (off : Nat) (bound : off+8 ≤ 24) : Same m u (block i+off) 8 := by
    intro j hj
    rw [Nat.add_assoc]
    exact same (off+j) (by omega)
  exact ⟨(atOff 0 (by decide)).wordAt b.pointer,(atOff 8 (by decide)).wordAt b.width,
    (atOff 16 (by decide)).wordAt b.identity⟩

theorem Recorded.keep (r : Recorded m i) (same : Same m u (event i) 32) : Recorded u i := by
  have bytes : LocalCHash.Same m u (event i+8) 24 := by
    intro j hj
    rw [Nat.add_assoc]
    exact same (8+j) (by omega)
  exact ⟨(same 0 (by decide)).trans r.tag,bytes.image.trans r.data⟩

theorem registered (s : Static v m) (idx : i ≤ 2)
    (w : Write m u (block i) (image 8208 48 (i+1))) : Block v u i := by
  have addr : block i + 36 ≤ 8192 := by unfold block; omega
  have field (off y : Nat) (width : off+8 ≤ 36) (bound : y < 2^64)
      (part : (((image 8208 48 (i+1)).drop off).take 8) = LocalCHash.encode y) :
      word v u (block i+off) 8 = some y := by
    have got := w.field off (by rw [size]; exact width)
    rw [part,LocalCHash.decoded bound] at got
    have live : Readable u (block i+off) 8 := by
      intro j hj
      rw [Nat.add_assoc]
      exact w.live (off+j) (by rw [size]; omega)
    rw [LocalCAggregate.publicWord (s.pub (by omega)) live,got]
  exact ⟨field 0 _ (by decide) (by decide) rfl,field 8 _ (by decide) (by decide) rfl,
    field 16 _ (by decide) (by omega) rfl⟩

structure Captured (v : Visible) (m u : Memory) (i : Nat) : Prop where
  tick : word v u 888 8 = some (i+1)
  record : Recorded u i
  map : Mapped m u
  frame : ∀ j, (j < 888 ∨ 896 ≤ j) → j ≠ event i →
    (j < event i+8 ∨ event i+32 ≤ j) → u j = m j

theorem Captured.keep (done : Captured v m u i) {a k : Nat}
    (count : a+k ≤ 888 ∨ 896 ≤ a) (slot : a+k ≤ event i ∨ event i+32 ≤ a) :
    Same m u a k := by
  intro j hj
  apply done.frame <;> omega

theorem captured (p : Policy) (s : Static v m) (idx : i ≤ 2)
    (old : word v m 888 8 = some i) (b : Block v m i) :
    ∃ u, Run v p (capture v (block i)) m u ∧ Captured v m u i := by
  obtain ⟨u,change,update⟩ := bumped p old (by omega) true
  have endAddr : event i + 32 ≤ 8192 := by unfold event; omega
  obtain ⟨t,tag,w⟩ := putRun p (s.after change.map) (event i) [65] (by simp; omega)
  let bs := fields (i+1) 8208 48
  have n : bs.length = 24 := by simp [bs,fields,LocalCHash.encodeSize]
  obtain ⟨out,words,last⟩ := putRun p ((s.after change.map).after (mapped w)) (event i+8) bs (by omega)
  have done : Run v p (push v (i+1) 8208 48) m out :=
    update (fun _ => LocalCHash.joinInserts (putInserts ..) (putInserts ..)) (tag.thenDo words)
  have bounds : 896 ≤ event i := by unfold event; omega
  refine ⟨out, ?_, ?_, ?_, change.map.trans ((mapped w).trans (mapped last)), ?_⟩
  · unfold capture
    apply Run.read old
    · intro tick
      split
      · exact LocalCHash.loadInserts fun _ => LocalCHash.loadInserts fun _ =>
          LocalCHash.loadInserts fun _ => pushInserts ..
      · exact .stop
    rw [if_pos (show i < 80 by omega)]
    apply Run.read b.identity (fun _ => LocalCHash.loadInserts fun _ =>
      LocalCHash.loadInserts fun _ => pushInserts ..)
    apply Run.read b.pointer (fun _ => LocalCHash.loadInserts fun _ => pushInserts ..)
    exact Run.read b.width (fun _ => pushInserts ..) done
  · have h : Same u t 888 8 := w.same (by omega)
    have k : Same t out 888 8 := last.same (by omega)
    exact (h.trans k).wordAt change.got
  · constructor
    · rw [last.frame _ (by simp only [inside]; omega)]
      have h := w.image
      simpa [window,List.range_succ] using h
    · have h := last.image
      rw [n] at h
      exact h
  · intro j count tagAddr outside
    rw [last.frame _ (by simp only [inside]; omega),w.frame _ (by simp only [inside,List.length_cons,List.length_nil]; omega)]
    exact change.frame j (by simp only [inside]; omega)

run_cmd do
  checkNativeProofAxioms ``Block.keep
  checkNativeProofAxioms ``Recorded.keep
  checkNativeProofAxioms ``registered
  checkNativeProofAxioms ``Captured.keep
  checkNativeProofAxioms ``captured

end NativeProof.LocalCGrant
