import LocalCPrepareWrite

/-!
capture_event observes the allocated block before input fills it.
This production chooses the left-to-right order of the three field
reads, then increments the event count. The two stores describe only
the named members of the event, excluding the padding after op.
-/
namespace NativeProof.LocalCPrepare
open LocalCFrame (Memory Visible inside)
open LocalCEvaluation (Policy Inserts)
open LocalCImages (Code)
open LocalCInput (put putInserts)
open LocalCHash (load encode)
open LocalCTest (word)
open LocalCLookupIO (seq)

def fields (id ptr n : Nat) := encode id ++ encode ptr ++ encode n

def push (v : Visible) (id ptr n : Nat) : Code :=
  bump v 888 true fun j =>
    seq (put v (event j) [65]) (put v (event j+8) (fields id ptr n))

def capture (v : Visible) (b : Nat) : Code :=
  load v 888 8 fun tick =>
    if tick < 80 then
      load v (b+16) 8 fun id =>
      load v b 8 fun ptr =>
      load v (b+8) 8 fun n => push v id ptr n
    else .stop

theorem pushInserts (v : Visible) (id ptr n : Nat) :
    Inserts v (push v id ptr n) (push v id ptr n) :=
  bumpInserts fun _ => LocalCHash.joinInserts (putInserts ..) (putInserts ..)

theorem captureInserts (v : Visible) (b : Nat) :
    Inserts v (capture v b) (capture v b) := by
  unfold capture
  apply LocalCHash.loadInserts
  intro tick
  split
  · exact LocalCHash.loadInserts fun _ => LocalCHash.loadInserts fun _ =>
      LocalCHash.loadInserts fun _ => pushInserts ..
  · exact .stop

structure Captured (v : Visible) (m u : Memory) (i : Nat) : Prop where
  tick : word v u 888 8 = some (i+1)
  map : Mapped m u
  frame : ∀ j, (j < 888 ∨ 896 ≤ j) → (j < event i ∨ event i+32 ≤ j) → u j = m j

variable {v : Visible} {m u : Memory} {i n : Nat}

theorem Captured.keep (done : Captured v m u i) {a k : Nat}
    (count : a+k ≤ 888 ∨ 896 ≤ a) (eventSlot : a+k ≤ event i ∨ event i+32 ≤ a) :
    Same m u a k := by
  intro j hj
  apply done.frame <;> omega

theorem captured (p : Policy) (s : Static v m) (idx : i < 2)
    (old : word v m 888 8 = some i) (b : Registered v m i n) :
    ∃ u, Run v p (capture v (block i)) m u ∧ Captured v m u i := by
  obtain ⟨u,change,update⟩ := bumped p old (by omega) true
  have endAddr : event i + 32 ≤ 8192 := by unfold event; omega
  obtain ⟨t,tag,w⟩ := putRun p (s.after change.map) (event i) [65] (by simp; omega)
  let bs := fields (i+1) (heap i) n
  have size : bs.length = 24 := by simp [bs,fields,LocalCHash.encodeSize]
  obtain ⟨out,words,last⟩ := putRun p ((s.after change.map).after (mapped w)) (event i+8) bs (by omega)
  have done : Run v p (push v (i+1) (heap i) n) m out :=
    update (fun _ => LocalCHash.joinInserts (putInserts ..) (putInserts ..)) (tag.thenDo words)
  have bounds : 896 ≤ event i := by unfold event; omega
  refine ⟨out, ?_, ?_, change.map.trans ((mapped w).trans (mapped last)), ?_⟩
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
    exact Run.read b.size (fun _ => pushInserts ..) done
  · have h : Same u t 888 8 := w.same (by omega)
    have k : Same t out 888 8 := last.same (by omega)
    exact (h.trans k).wordAt change.got
  · intro j count outside
    rw [last.frame _ (by simp only [inside]; omega),w.frame _ (by simp [inside]; omega)]
    exact change.frame j (by simp only [inside]; omega)

run_cmd do
  checkNativeProofAxioms ``pushInserts
  checkNativeProofAxioms ``captureInserts
  checkNativeProofAxioms ``Captured.keep
  checkNativeProofAxioms ``captured

end NativeProof.LocalCPrepare
