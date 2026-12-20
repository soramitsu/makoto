import LocalCCleanupFacts
import LocalCFree
import LocalCRelease

/-!
The two private journals record the address, identity and length while
the allocation is still live. Only then can the registry be compacted
and the payload released. On an empty argument no journal or counter
changes. State indices count actual releases, not destructor invocations.
-/
namespace NativeProof.LocalCCleanup
open LocalCFrame (Visible Memory Byte)
open LocalCPrepare (Run Same block event used heap)
open LocalCEvaluation (Policy Inserts)
open LocalCLookupIO (seq)
open LocalCTest (word)

def freeInput (v : Visible) (addr size : Nat) :=
  seq (record v addr size) (retire v addr size)

def Outside (total i n j : Nat) :=
  (j < 864 ∨ 872 ≤ j) ∧ (j < 888 ∨ 932 ≤ j) ∧
  (j < event (total+i) ∨ event (total+i)+32 ≤ j) ∧ (j < 6984 ∨ 6992 ≤ j) ∧
  (j < 7048+16*i ∨ 7048+16*i+16 ≤ j) ∧ (j < heap i ∨ heap i+n ≤ j)

def Gone (u : Memory) (total i n : Nat) :=
  Logged u (heap i) n i (total+i) ∧ ∀ j, j < n → u (heap i+j) = .freed

structure Step (v : Visible) (m u : Memory) (total i : Nat) (bs : List Byte) : Prop where
  state : State v u total (used i bs)
  skip : bs = [] → u = m
  gone : bs ≠ [] → Gone u total i bs.length
  copy : bs ≠ [] → ∀ j, j < 36 → u (block 0+j) = m (block (total-(i+1))+j)
  frame : ∀ j, Outside total i bs.length j → u j = m j

variable {m b u : Memory} {v : Visible} {total i : Nat} {bs : List Byte}

theorem freeInputInserts (v : Visible) (a n : Nat) :
    Inserts v (freeInput v a n) (freeInput v a n) :=
  LocalCHash.joinInserts (recordInserts ..) (retireInserts ..)

theorem afterRecord (p : Policy) (env : State v m total i) (lt : i < total)
    (slot : Slot v m 0 i bs.length) (lo : 0 < bs.length) (hi : bs.length ≤ 8)
    (entry : Recorded v m b (heap i) bs.length i (total+i)) :
    ∃ u, Run v p (retire v (heap i) bs.length) b u ∧
      Retired v b u (heap i) bs.length (total-(i+1)) := by
  have limit := env.bound
  have same {a n : Nat} (h : a+n ≤ 888 ∨ (896 ≤ a ∧ a+n ≤ 4096) ∨ 8192 ≤ a) :
      Same m b a n := by
    intro j hj
    apply entry.frame <;> (try simp only [event]) <;> omega
  have last := env.slots (total-(i+1)) (by omega)
  have counter := (same (by decide)).wordAt env.live
  rw [show total-i = total-(i+1)+1 by omega] at counter
  exact retired p entry.s counter (by omega) ((same (by unfold block;omega)).live last)
    (by unfold heap;omega) (by unfold heap;omega) lo
    ((same (by unfold heap;omega)).live slot.bytes)

theorem advance (env : State v m total i) (lt : i < total) (ne : bs ≠ [])
    (hi : bs.length ≤ 8) (entry : Recorded v m b (heap i) bs.length i (total+i))
    (last : Retired v b u (heap i) bs.length (total-(i+1))) :
    Step v m u total i bs := by
  have bound := env.bound
  have same {a n : Nat} (range : a+n ≤ 864 ∨ (872 ≤ a ∧ a+n ≤ 896) ∨
      (932 ≤ a ∧ a+n ≤ 8192)) : Same b u a n := by
    intro j hj
    apply last.frame <;> (try simp only [heap]) <;> omega
  have frame (j : Nat) (outside : Outside total i bs.length j) : u j = m j := by
    unfold Outside at outside
    rw [last.frame _ outside.1 (by omega) outside.2.2.2.2.2]
    exact entry.frame _ (by omega) outside.2.2.2.1 outside.2.2.2.2.1 outside.2.2.1
  have unchanged {a n : Nat} (h : (872 ≤ a ∧ a+n ≤ 888) ∨ (6960 ≤ a ∧ a+n ≤ 6984)) :
      Same m u a n := by
    intro j hj
    apply frame
    unfold Outside event heap
    omega
  have copied (j : Nat) (hj : j < 36) :
      u (block 0+j) = m (block (total-(i+1))+j) := by
    rw [last.copy j hj]
    apply entry.frame <;> simp only [block,event] <;> omega
  have gone : Gone u total i bs.length := by
    exact ⟨entry.logged.keep (same (by omega)) (same (by unfold event; omega)),last.freed⟩
  refine ⟨?_,fun nil => (ne nil).elim,fun _ => gone,fun _ => copied,frame⟩
  rw [used,if_neg ne]
  refine ⟨last.s,bound,by omega,(unchanged (by decide)).wordAt env.row,
    (unchanged (by decide)).wordAt env.active,last.live,
    (unchanged (by decide)).wordAt env.serial,(same (by decide)).wordAt entry.drops,?_,?_⟩
  · rw [← Nat.add_assoc]
    exact (same (by decide)).wordAt entry.tick
  · intro j hj
    have zero : j = 0 := by omega
    subst j
    intro k hk
    rw [copied k hk]
    exact env.slots _ (by omega) k hk

theorem freeRun (p : Policy) (env : State v m total i) (lt : i < total)
    (slot : Slot v m 0 i bs.length) (ne : bs ≠ []) (hi : bs.length ≤ 8) :
    ∃ u, Run v p (freeInput v (heap i) bs.length) m u ∧ Step v m u total i bs := by
  have limit := env.bound
  have live := env.live
  rw [show total-i = total-(i+1)+1 by omega] at live
  obtain ⟨b,log,entry⟩ := recorded p env.s live slot.ptr slot.size slot.id env.active
    env.drops env.tick (by omega) (by omega) hi
  obtain ⟨u,releaseRun,last⟩ := afterRecord p env lt slot (List.length_pos_iff.mpr ne) hi entry
  exact ⟨u,log.thenDo releaseRun,advance env lt ne hi entry last⟩

run_cmd do
  checkNativeProofAxioms ``freeInputInserts
  checkNativeProofAxioms ``afterRecord
  checkNativeProofAxioms ``advance
  checkNativeProofAxioms ``freeRun

end NativeProof.LocalCCleanup
