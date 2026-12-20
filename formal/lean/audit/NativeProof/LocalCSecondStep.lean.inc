import LocalCSecondDropState

/-!
A failed insertion compacts the registry before releasing the payload.
The current address is independent of the previous occupant's slot.
-/
namespace NativeProof.LocalCSecond
open LocalCFrame (Visible Memory Byte)
open LocalCPrepare (Run Same block event used)
open LocalCEvaluation (Policy)
open LocalCCleanup (Retired retire retired freeInput)
open LocalCTest (word)

def Outside (total i ptr n j : Nat) :=
  (j < 864 ∨ 872 ≤ j) ∧ (j < 888 ∨ 932 ≤ j) ∧
  (j < event (total+i) ∨ event (total+i)+32 ≤ j) ∧ (j < 6984 ∨ 6992 ≤ j) ∧
  (j < 7048+16*i ∨ 7048+16*i+16 ≤ j) ∧ (j < ptr ∨ ptr+n ≤ j)

def Gone (u : Memory) (base total i ptr n : Nat) :=
  Logged u ptr n i (total+i) (base+i) 1 ∧ ∀ j, j < n → u (ptr+j) = .freed

structure Step (v : Visible) (m u : Memory) (base total i ptr : Nat) (bs : List Byte) : Prop where
  state : State v u base total (used i bs)
  skip : bs = [] → u = m
  gone : bs ≠ [] → Gone u base total i ptr bs.length
  copy : bs ≠ [] → ∀ j, j < 36 → u (block 0+j) = m (block (total-(i+1))+j)
  frame : ∀ j, Outside total i ptr bs.length j → u j = m j

variable {m b u : Memory} {v : Visible} {base total i ptr : Nat} {bs : List Byte}

theorem afterRecord (p : Policy) (env : State v m base total i) (lt : i < total)
    (slot : Slot v m 0 (base+i) ptr bs.length) (lo : 0 < bs.length) (hi : bs.length ≤ 8)
    (entry : Recorded v m b ptr bs.length i (total+i) (base+i) 1) :
    ∃ u, Run v p (retire v ptr bs.length) b u ∧
      Retired v b u ptr bs.length (total-(i+1)) := by
  have limit := env.bound
  have same {a n : Nat} (h : a+n ≤ 888 ∨ (896 ≤ a ∧ a+n ≤ 4096) ∨ 8192 ≤ a) :
      Same m b a n := by
    intro j hj
    apply entry.frame <;> (try simp only [event]) <;> omega
  have last := env.slots (total-(i+1)) (by omega)
  have counter := (same (by decide)).wordAt env.live
  rw [show total-i = total-(i+1)+1 by omega] at counter
  exact retired p entry.s counter (by omega) ((same (by unfold block;omega)).live last)
    slot.range.1 slot.range.2 lo
    ((same (by right;right;exact slot.range.1)).live slot.bytes)

theorem advance (env : State v m base total i) (lt : i < total) (ne : bs ≠ [])
    (rangePtr : 8192 ≤ ptr) (entry : Recorded v m b ptr bs.length i (total+i) (base+i) 1)
    (last : Retired v b u ptr bs.length (total-(i+1))) :
    Step v m u base total i ptr bs := by
  have bound := env.bound
  have same {a n : Nat} (range : a+n ≤ 864 ∨ (872 ≤ a ∧ a+n ≤ 896) ∨
      (932 ≤ a ∧ a+n ≤ 8192)) : Same b u a n := by
    intro j hj
    apply last.frame <;> omega
  have frame (j : Nat) (outside : Outside total i ptr bs.length j) : u j = m j := by
    unfold Outside at outside
    rw [last.frame _ outside.1 (by omega) outside.2.2.2.2.2]
    exact entry.frame _ (by omega) outside.2.2.2.1 outside.2.2.2.2.1 outside.2.2.1
  have unchanged {a n : Nat} (h : (872 ≤ a ∧ a+n ≤ 888) ∨ (6960 ≤ a ∧ a+n ≤ 6984)) :
      Same m u a n := by
    intro j hj
    apply frame
    unfold Outside event
    omega
  have copied (j : Nat) (hj : j < 36) :
      u (block 0+j) = m (block (total-(i+1))+j) := by
    rw [last.copy j hj]
    apply entry.frame <;> simp only [block,event] <;> omega
  have gone : Gone u base total i ptr bs.length := by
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

theorem freeRun (p : Policy) (env : State v m base total i) (lt : i < total)
    (slot : Slot v m 0 (base+i) ptr bs.length) (ne : bs ≠ []) (hi : bs.length ≤ 8) :
    ∃ u, Run v p (freeInput v ptr bs.length) m u ∧ Step v m u base total i ptr bs := by
  have limit := env.bound
  have live := env.live
  rw [show total-i = total-(i+1)+1 by omega] at live
  obtain ⟨b,log,entry⟩ := recorded p env.s live slot.ptr slot.size slot.id env.active
    env.drops env.tick (by omega) (by omega) hi
  obtain ⟨u,releaseRun,last⟩ := afterRecord p env lt slot (List.length_pos_iff.mpr ne) hi entry
  exact ⟨u,log.thenDo releaseRun,advance env lt ne slot.range.1 entry last⟩


run_cmd do
  checkNativeProofAxioms ``afterRecord
  checkNativeProofAxioms ``advance
  checkNativeProofAxioms ``freeRun

end NativeProof.LocalCSecond
