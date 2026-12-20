import LocalCRelease

/-!
A release always searches the current live registry. On the second
row the ordinal in the drop log is independent of the allocation ID.
Both an in-call release and the caller's disposal of a borrowed query
use the same journal operations. Preserve the flag actually read.
-/
namespace NativeProof.LocalCSecond
open LocalCFrame (Memory Visible Cell window inside)
open LocalCPrepare (Static Run Same bumped putRun mapped event fields)
open LocalCEvaluation (Policy)
open LocalCInput (putInserts)
open LocalCHash (loadInserts)
open LocalCTest (word)
open LocalCCleanup (dropBytes dropLog dropSize dropStore dropFields dropBytesWidth
  required requireInserts dropStoreInserts foundTwice record releasedEvent)

variable {v : Visible} {m u : Memory} {i n a t serial flag k : Nat}

structure Dropped (v : Visible) (m u : Memory) (i n serial flag : Nat) : Prop where
  s : Static v u
  drops : word v u 6984 8 = some (i+1)
  drop : window u ⟨7048+16*i,16⟩ = (dropBytes (serial+1) flag n).map Cell.byte
  frame : ∀ j, (j < 6984 ∨ 6992 ≤ j) → (j < 7048+16*i ∨ 7048+16*i+16 ≤ j) → u j = m j

theorem storeDrop (p : Policy) (s : Static v m)
    (drops : word v m 6984 8 = some i) (idx : i < 2) (n : Nat) :
    ∃ u, Run v p (dropStore v (serial+1) flag n) m u ∧ Dropped v m u i n serial flag := by
  obtain ⟨t,incr,step⟩ := bumped p drops (by omega) true
  obtain ⟨u,save,w⟩ := putRun p (s.after incr.map) (7048+16*i) (dropBytes (serial+1) flag n)
    (by rw [dropBytesWidth]; omega)
  have kept : Same t u 6984 8 := w.same (by omega)
  refine ⟨u,step (fun _ => putInserts ..) save,(s.after incr.map).after (mapped w),
    kept.wordAt incr.got,?_,?_⟩
  · have bytes := w.image
    rw [dropBytesWidth] at bytes
    exact bytes
  · intro j counter away
    rw [w.frame _ (by simp only [inside,dropBytesWidth]; omega)]
    exact incr.frame j (by simp only [inside]; omega)

theorem dropped (p : Policy) (s : Static v m)
    (size : word v m 904 8 = some n) (identity : word v m 912 8 = some (serial+1))
    (active : word v m 880 4 = some flag) (drops : word v m 6984 8 = some i)
    (idx : i < 2) (len : n ≤ 8) :
    ∃ u, Run v p (dropLog v) m u ∧ Dropped v m u i n serial flag := by
  have ok := required (test := fun j => decide (j < 80)) p drops
    (decide_eq_true (by omega))
  have checked : Run v p (dropSize v) m m := by
    unfold dropSize
    apply Run.read size
    · intro n
      split
      · exact .done
      · exact requireInserts
    rw [if_pos len]
    exact Run.skip
  obtain ⟨u,run,result⟩ := storeDrop (serial := serial) (flag := flag) p s drops idx n
  refine ⟨u,ok.thenDo (checked.thenDo ?_),result⟩
  unfold dropFields
  apply Run.read identity (fun _ => loadInserts fun _ =>
    loadInserts fun _ => dropStoreInserts ..)
  apply Run.read active (fun _ => loadInserts fun _ => dropStoreInserts ..)
  exact Run.read size (fun _ => dropStoreInserts ..) run

structure Logged (u : Memory) (a n i t serial flag : Nat) : Prop where
  drop : window u ⟨7048+16*i,16⟩ = (dropBytes (serial+1) flag n).map Cell.byte
  tag : u (event t) = .byte 70
  data : window u ⟨event t+8,24⟩ = (fields (serial+1) a n).map Cell.byte

structure Recorded (v : Visible) (m u : Memory) (a n i t serial flag : Nat) : Prop where
  s : Static v u
  drops : word v u 6984 8 = some (i+1)
  tick : word v u 888 8 = some (t+1)
  logged : Logged u a n i t serial flag
  frame : ∀ j, (j < 888 ∨ 896 ≤ j) → (j < 6984 ∨ 6992 ≤ j) →
    (j < 7048+16*i ∨ 7048+16*i+16 ≤ j) → (j < event t ∨ event t+32 ≤ j) → u j = m j

theorem Logged.keep (log : Logged m a n i t serial flag) (drop : Same m u (7048+16*i) 16)
    (entry : Same m u (event t) 32) : Logged u a n i t serial flag := by
  have bytes : LocalCHash.Same m u (event t+8) 24 := by
    intro j hj
    rw [Nat.add_assoc]
    exact entry (8+j) (by omega)
  exact ⟨(LocalCHash.Same.image drop).trans log.drop,
    (entry 0 (by decide)).trans log.tag,bytes.image.trans log.data⟩

theorem recorded (p : Policy) (s : Static v m) (live : word v m 864 8 = some (k+1))
    (ptr : word v m 896 8 = some a) (size : word v m 904 8 = some n)
    (identity : word v m 912 8 = some (serial+1)) (active : word v m 880 4 = some flag)
    (drops : word v m 6984 8 = some i) (tick : word v m 888 8 = some t)
    (idx : i < 2) (clock : t < 4) (len : n ≤ 8) :
    ∃ u, Run v p (record v a n) m u ∧ Recorded v m u a n i t serial flag := by
  have find := foundTwice p live ptr size len
  obtain ⟨b,first,drop⟩ := dropped p s size identity active drops idx len
  have before {addr : Nat} (h : addr+8 ≤ 6984) : Same m b addr 8 :=
    fun j hj => drop.frame _ (by omega) (by omega)
  obtain ⟨u,second,entry⟩ := releasedEvent p drop.s
    ((before (by decide)).wordAt ptr) ((before (by decide)).wordAt size)
    ((before (by decide)).wordAt identity) ((before (by decide)).wordAt tick) clock
  have high : event t+32 ≤ 6984 := by unfold event; omega
  have after {addr width : Nat} (lo : 6984 ≤ addr) : Same b u addr width :=
    fun j hj => entry.frame _ (by omega) (by omega) (by omega)
  refine ⟨u,find.thenDo (first.thenDo second),entry.s,
    (after (by decide)).wordAt drop.drops,entry.tick,⟨?_,entry.tag,entry.data⟩,?_⟩
  · exact (LocalCHash.Same.image (after (by omega))).trans drop.drop
  · intro j count ndrops dest ev
    exact (entry.frame _ count (by omega) (by omega)).trans (drop.frame _ ndrops dest)


run_cmd do
  checkNativeProofAxioms ``storeDrop
  checkNativeProofAxioms ``dropped
  checkNativeProofAxioms ``Logged.keep
  checkNativeProofAxioms ``recorded

end NativeProof.LocalCSecond
