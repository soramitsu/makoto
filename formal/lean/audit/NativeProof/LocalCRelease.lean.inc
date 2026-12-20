import LocalCReleaseDrop
import LocalCReleaseEvent

/-!
From checked_release through the two submissions to the in-memory
journals, immediately before decrementing live and copying the last
block. Both searches, all counter checks, postfix increments and the
actual named fields of the two records come from this execution.
-/
namespace NativeProof.LocalCCleanup
open LocalCFrame (Visible Memory Cell window)
open LocalCPrepare (Static Run Same event fields)
open LocalCEvaluation (Inserts Policy)
open LocalCHash (joinInserts)
open LocalCTest (word)
open LocalCImages (Code)
open LocalCLookupIO (seq)

def record (v : Visible) (ptr n : Nat) : Code :=
  seq (findTwice v ptr n) (seq (dropLog v) (eventLog v))

structure Logged (u : Memory) (a n i t : Nat) : Prop where
  drop : window u ⟨7048+16*i,16⟩ = (dropBytes (i+1) 1 n).map Cell.byte
  tag : u (event t) = .byte 70
  data : window u ⟨event t+8,24⟩ = (fields (i+1) a n).map Cell.byte

structure Recorded (v : Visible) (m u : Memory) (a n i t : Nat) : Prop where
  s : Static v u
  drops : word v u 6984 8 = some (i+1)
  tick : word v u 888 8 = some (t+1)
  logged : Logged u a n i t
  frame : ∀ j, (j < 888 ∨ 896 ≤ j) → (j < 6984 ∨ 6992 ≤ j) →
    (j < 7048+16*i ∨ 7048+16*i+16 ≤ j) → (j < event t ∨ event t+32 ≤ j) → u j = m j

variable {m u : Memory} {v : Visible} {a n i t k : Nat}

theorem Logged.keep (log : Logged m a n i t) (drop : Same m u (7048+16*i) 16)
    (entry : Same m u (event t) 32) : Logged u a n i t := by
  have bytes : LocalCHash.Same m u (event t+8) 24 := by
    intro j hj
    rw [Nat.add_assoc]
    exact entry (8+j) (by omega)
  exact ⟨(LocalCHash.Same.image drop).trans log.drop,
    (entry 0 (by decide)).trans log.tag,bytes.image.trans log.data⟩

theorem recordInserts (v : Visible) (ptr n : Nat) :
    Inserts v (record v ptr n) (record v ptr n) :=
  joinInserts (findTwiceInserts ..) (joinInserts (dropLogInserts v) (eventLogInserts v))

theorem recorded (p : Policy) (s : Static v m) (live : word v m 864 8 = some (k+1))
    (ptr : word v m 896 8 = some a) (size : word v m 904 8 = some n)
    (identity : word v m 912 8 = some (i+1)) (active : word v m 880 4 = some 1)
    (drops : word v m 6984 8 = some i) (tick : word v m 888 8 = some t)
    (idx : i < 2) (clock : t < 4) (len : n ≤ 8) :
    ∃ u, Run v p (record v a n) m u ∧ Recorded v m u a n i t := by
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
  checkNativeProofAxioms ``Logged.keep
  checkNativeProofAxioms ``recordInserts
  checkNativeProofAxioms ``recorded

end NativeProof.LocalCCleanup
