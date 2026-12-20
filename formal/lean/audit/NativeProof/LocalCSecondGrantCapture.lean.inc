import LocalCRegrantCapture

/-!
The third possible slot now carries the bucket registration, which
can receive ID five even though the registry contains at most three
entries. Decode the named fields before recording the allocation.
-/
namespace NativeProof.LocalCSecondGrant
open LocalCFrame (Visible Memory inside window)
open LocalCEvaluation (Policy)
open LocalCPrepare (Static Run Same block event fields capture push
  image size pushInserts putRun mapped bumped)
open LocalCRegrant (Registered Recorded)
open LocalCMove (Readable)
open LocalCInput (Write putInserts)
open LocalCHash (encode decoded loadInserts joinInserts)
open LocalCTest (word)

variable {m u : Memory} {v : Visible} {i s : Nat}

theorem registered (stat : Static v m) (idx : i ≤ 2) (limit : s ≤ 4)
    (w : Write m u (block i) (image 8208 48 (s+1))) :
    Registered v u i s 8208 48 := by
  have endAddr : block i + 36 ≤ 8192 := by unfold block; omega
  have field (off x : Nat) (width : off+8 ≤ 36) (small : x < 2^64)
      (part : (((image 8208 48 (s+1)).drop off).take 8) = encode x) :
      word v u (block i+off) 8 = some x := by
    have got := w.field off (by rw [size]; exact width)
    rw [part,decoded small] at got
    have live : Readable u (block i+off) 8 := by
      intro j hj
      rw [Nat.add_assoc]
      exact w.live (off+j) (by rw [size]; omega)
    rw [LocalCAggregate.publicWord (stat.pub (by omega)) live,got]
  exact ⟨field 0 _ (by decide) (by omega) rfl,field 8 _ (by decide) (by omega) rfl,
    field 16 _ (by decide) (by omega) rfl⟩

theorem captureRun (p : Policy) (stat : Static v m) (idx : i ≤ 2)
    (old : word v m 888 8 = some i) (b : Registered v m i s 8208 48) :
    ∃ u, Run v p (capture v (block i)) m u ∧ Recorded v m u i s 8208 48 := by
  obtain ⟨u,change,update⟩ := bumped p old (by omega) true
  have endAddr : event i + 32 ≤ 8192 := by unfold event; omega
  obtain ⟨t,tag,w⟩ := putRun p (stat.after change.map) (event i) [65] (by simp; omega)
  let bs := fields (s+1) 8208 48
  have width : bs.length = 24 := by simp [bs,fields,LocalCHash.encodeSize]
  let next := (stat.after change.map).after (mapped w)
  obtain ⟨out,words,last⟩ := putRun p next (event i+8) bs (by omega)
  have done : Run v p (push v (s+1) 8208 48) m out :=
    update (fun _ => joinInserts (putInserts ..) (putInserts ..)) (tag.thenDo words)
  have start : 896 ≤ event i := by unfold event; omega
  refine ⟨out,?_,?_,?_,change.map.trans ((mapped w).trans (mapped last)),?_⟩
  · unfold capture
    apply Run.read old
    · intro tick
      split
      · exact loadInserts fun _ => loadInserts fun _ => loadInserts fun _ => pushInserts ..
      · exact .stop
    rw [if_pos (by omega : i < 80)]
    apply Run.read b.identity (fun _ => loadInserts fun _ => loadInserts fun _ => pushInserts ..)
    apply Run.read b.pointer (fun _ => loadInserts fun _ => pushInserts ..)
    exact Run.read b.size (fun _ => pushInserts ..) done
  · have a : Same u t 888 8 := w.same (by omega)
    have b : Same t out 888 8 := last.same (by omega)
    exact (a.trans b).wordAt change.got
  · constructor
    · rw [last.frame _ (by simp only [inside]; omega)]
      simpa [window,List.range_succ] using w.image
    · have written := last.image
      rw [width] at written
      exact written
  · intro j counter op other
    rw [last.frame _ (by simp only [inside]; omega),w.frame _ (by simp [inside]; omega)]
    exact change.frame j (by simp only [inside]; omega)

run_cmd do
  checkNativeProofAxioms ``registered
  checkNativeProofAxioms ``captureRun

end NativeProof.LocalCSecondGrant
