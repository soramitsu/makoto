import LocalCPrepareRead

/-!
An arena record contains one tag and three named words. No proof
about the seven padding bytes is needed. Recover the actual allocation
record while the pointer is live, before any key or value is dropped.
-/
namespace NativeProof.LocalCArena
open LocalCFrame (Memory Visible Cell Byte window inside)
open LocalCEvaluation (Policy)
open LocalCPrepare
open LocalCTest (word)
open LocalCInput (putInserts)

structure Entry (m : Memory) (t : Nat) (op : Byte) (i n : Nat) : Prop where
  tag : m (event t) = .byte op
  data : window m ⟨event t+8,24⟩ = (fields (i+1) (heap i) n).map Cell.byte

variable {v : Visible} {m u : Memory} {i n t : Nat} {op : Byte}

theorem Entry.keep (entry : Entry m t op i n) (same : Same m u (event t) 32) :
    Entry u t op i n := by
  have body : LocalCHash.Same m u (event t+8) 24 := by
    intro j hj
    rw [Nat.add_assoc]
    exact same (8+j) (by omega)
  exact ⟨(same 0 (by decide)).trans entry.tag,body.image.trans entry.data⟩

theorem allocation (p : Policy) (s : Static v m) (idx : i < 2)
    (old : word v m 888 8 = some i) (b : Registered v m i n) :
    ∃ u, Run v p (capture v (block i)) m u ∧ Same m u (block i) 36 ∧ Entry u i 65 i n := by
  obtain ⟨u,change,update⟩ := bumped p old (by omega) true
  have endAddr : event i + 32 ≤ 8192 := by unfold event; omega
  obtain ⟨t,tag,w⟩ := putRun p (s.after change.map) (event i) [65] (by simp; omega)
  let bs := fields (i+1) (heap i) n
  have size : bs.length = 24 := by simp [bs,fields,LocalCHash.encodeSize]
  obtain ⟨out,words,last⟩ := putRun p ((s.after change.map).after (mapped w)) (event i+8) bs (by omega)
  have done : Run v p (push v (i+1) (heap i) n) m out :=
    update (fun _ => LocalCHash.joinInserts (putInserts ..) (putInserts ..)) (tag.thenDo words)
  have bounds : 896 ≤ event i := by unfold event; omega
  refine ⟨out,?_,?_,?_,?_⟩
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
  · intro j hj
    rw [last.frame _ (by simp only [inside]; unfold block event;omega),
      w.frame _ (by simp only [inside]; unfold block event;omega)]
    exact change.frame _ (by simp only [inside]; unfold block;omega)
  · rw [last.frame _ (by simp only [inside];omega)]
    simpa [window,List.range_succ] using w.image
  · have h := last.image
    rw [size] at h
    exact h

run_cmd do
  checkNativeProofAxioms ``Entry.keep
  checkNativeProofAxioms ``allocation

end NativeProof.LocalCArena
