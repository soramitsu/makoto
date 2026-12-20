import LocalCPrepareCapture

/-!
Record the release event at the old event index. The three block
members are read again after the drop log write. As on allocation,
only the named fields are stored. Padding after the tag stays untouched.
-/
namespace NativeProof.LocalCCleanup
open LocalCFrame (Visible Memory Cell window inside)
open LocalCPrepare (Static Run Same event fields bump bumped bumpInserts putRun mapped)
open LocalCEvaluation (Inserts Policy)
open LocalCHash (load loadInserts joinInserts)
open LocalCInput (put putInserts)
open LocalCTest (word)
open LocalCImages (Code)
open LocalCLookupIO (seq)

def eventStore (v : Visible) (id ptr n : Nat) :=
  bump v 888 true fun j =>
    seq (put v (event j) [70]) (put v (event j+8) (fields id ptr n))

def eventLog (v : Visible) : Code :=
  load v 888 8 fun tick =>
    if tick < 80 then
      load v 912 8 fun id =>
      load v 896 8 fun ptr =>
      load v 904 8 fun n => eventStore v id ptr n
    else .stop

structure ReleasedEvent (v : Visible) (m u : Memory) (a n i t : Nat) : Prop where
  s : Static v u
  tick : word v u 888 8 = some (t+1)
  tag : u (event t) = .byte 70
  data : window u ⟨event t+8,24⟩ = (fields (i+1) a n).map Cell.byte
  frame : ∀ j, (j < 888 ∨ 896 ≤ j) → j ≠ event t →
    (j < event t+8 ∨ event t+32 ≤ j) → u j = m j

variable {v : Visible} {m u : Memory} {a n i t : Nat}

theorem eventStoreInserts (v : Visible) (id ptr n : Nat) :
    Inserts v (eventStore v id ptr n) (eventStore v id ptr n) :=
  bumpInserts fun _ => joinInserts (putInserts ..) (putInserts ..)

theorem eventLogInserts (v : Visible) : Inserts v (eventLog v) (eventLog v) := by
  unfold eventLog
  apply loadInserts
  intro tick
  split
  · exact loadInserts fun _ => loadInserts fun _ => loadInserts fun _ => eventStoreInserts ..
  · exact .stop

theorem releasedEvent (p : Policy) (s : Static v m)
    (ptr : word v m 896 8 = some a) (size : word v m 904 8 = some n)
    (identity : word v m 912 8 = some (i+1)) (tick : word v m 888 8 = some t)
    (clock : t < 4) :
    ∃ u, Run v p (eventLog v) m u ∧ ReleasedEvent v m u a n i t := by
  obtain ⟨b,change,update⟩ := bumped p tick (by omega) true
  have endAddr : event t + 32 ≤ 8192 := by unfold event; omega
  obtain ⟨c,tag,w⟩ := putRun p (s.after change.map) (event t) [70] (by simp; omega)
  let bs := fields (i+1) a n
  have width : bs.length = 24 := by simp [bs,fields,LocalCHash.encodeSize]
  let env := (s.after change.map).after (mapped w)
  obtain ⟨u,words,last⟩ := putRun p env (event t+8) bs (by omega)
  have done : Run v p (eventStore v (i+1) a n) m u :=
    update (fun _ => joinInserts (putInserts ..) (putInserts ..)) (tag.thenDo words)
  have start : 896 ≤ event t := by unfold event; omega
  refine ⟨u,?_,env.after (mapped last),?_,?_,?_,?_⟩
  · unfold eventLog
    apply Run.read tick
    · intro j
      split
      · exact loadInserts fun _ => loadInserts fun _ => loadInserts fun _ => eventStoreInserts ..
      · exact .stop
    rw [if_pos (show t < 80 by omega)]
    apply Run.read identity (fun _ => loadInserts fun _ =>
      loadInserts fun _ => eventStoreInserts ..)
    apply Run.read ptr (fun _ => loadInserts fun _ => eventStoreInserts ..)
    exact Run.read size (fun _ => eventStoreInserts ..) done
  · have h : Same b c 888 8 := w.same (by omega)
    have k : Same c u 888 8 := last.same (by omega)
    exact (h.trans k).wordAt change.got
  · rw [last.frame _ (by simp only [inside]; omega)]
    have h := w.image
    simpa [window,List.range_succ] using h
  · have h := last.image
    rw [width] at h
    exact h
  · intro j count tagAddr outside
    rw [last.frame _ (by simp only [inside]; omega),
      w.frame _ (by simp only [inside,List.length_cons,List.length_nil]; omega)]
    exact change.frame j (by simp only [inside]; omega)

run_cmd do
  checkNativeProofAxioms ``eventStoreInserts
  checkNativeProofAxioms ``eventLogInserts
  checkNativeProofAxioms ``releasedEvent

end NativeProof.LocalCCleanup
