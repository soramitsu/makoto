import LocalCSecondRemoveClaim
import LocalCSecondRelease

/-!
The nonempty query has a live registration with identity base+1.
Its release is recorded outside the generated function. The last
slot is slot zero, including on a reused address. The compaction
copies the claimed slot to itself before releasing the entire range.
-/
namespace NativeProof.LocalCSecond.Remove
open LocalCFrame (Visible Memory Byte evaluate)
open LocalCPrepare (Run Static Same count used event)
open LocalCEvaluation (Policy)
open LocalCCleanup (freeInput retired)
open LocalCTest (word)

def Kept (a n j : Nat) :=
  (j < 864 ∨ 872 ≤ j) ∧ (j < 888 ∨ 932 ≤ j) ∧ (j < 4432 ∨ 4464 ≤ j) ∧
  (j < 6984 ∨ 6992 ≤ j) ∧ (j < 7048 ∨ 7064 ≤ j) ∧ (j < a ∨ a+n ≤ j)

structure Dropped (v : Visible) (m z : Memory) (base a : Nat) (key : List Byte) : Prop where
  stat : Static v z
  live : word v z 864 8 = some 0
  drops : word v z 6984 8 = some (used 0 key)
  tick : word v z 888 8 = some (2 * used 0 key)
  gone : key ≠ [] → Logged z a key.length 0 1 base 0 ∧
    (∀ j, j < key.length → z (a+j) = .freed) ∧ evaluate z (.release a key.length) = none
  empty : key = [] → z = m
  frame : ∀ j, Kept a key.length j → z j = m j

variable {v : Visible} {m u t : Memory} {base a b rows r : Nat} {key : List Byte}

theorem released (p : Policy) (s : Returned v m u base a b rows r key)
    (w : Claimed v u t key) (ne : key ≠ []) :
    ∃ z, Run v p (freeInput v a key.length) t z ∧ Dropped v u z base a key := by
  have obj : LocalCReuse.Object v u 0 base a 6992 24 key := s.ready.registry.left
  have act := obj.active ne
  have reg := act.registered
  obtain ⟨lo,hi⟩ := obj.place.range ne
  have pos := List.length_pos_iff.mpr ne
  have fixed {x n : Nat} (ok : x+n ≤ 928 ∨ 932 ≤ x) : Same u t x n :=
    fun _ _ => w.frame _ (by omega)
  have current : word v t 864 8 = some 1 := by
    apply (fixed (by decide)).wordAt
    simpa only [count,used,if_neg ne,if_true] using s.ready.registry.ids.counts.live
  have tick : word v t 888 8 = some 1 := by
    apply (fixed (by decide)).wordAt
    simpa only [count,used,if_neg ne,if_true] using s.ready.registry.ids.counts.tick
  obtain ⟨y,log,entry⟩ := recorded p w.stat current
    ((fixed (by decide)).wordAt reg.pointer) ((fixed (by decide)).wordAt reg.size)
    ((fixed (by decide)).wordAt reg.identity) ((fixed (by decide)).wordAt s.ready.outside)
    ((fixed (by decide)).wordAt s.ready.drops) tick (by decide) (by decide) obj.limit
  have same {x n : Nat} (ok : x+n ≤ 888 ∨ (896 ≤ x ∧ x+n ≤ 4096) ∨ 8192 ≤ x) :
      Same t y x n := by
    intro j hj
    apply entry.frame <;> (try simp only [event]) <;> omega
  obtain ⟨z,free,last⟩ := retired p entry.s ((same (by decide)).wordAt current)
    (by decide) ((same (by decide)).live (w.held ne).2) lo hi pos
    ((same (by omega)).live ((fixed (by omega)).live obj.bytes))
  have keep {x n : Nat} (ok : (872 ≤ x ∧ x+n ≤ 896) ∨ (932 ≤ x ∧ x+n ≤ 8192)) :
      Same y z x n := by
    intro j hj
    apply last.frame <;> omega
  refine ⟨z,log.thenDo free,last.s,last.live,?_,?_,?_,fun nil => (ne nil).elim,?_⟩
  · rw [used,if_neg ne]
    exact (keep (by decide)).wordAt entry.drops
  · rw [used,if_neg ne]
    exact (keep (by decide)).wordAt entry.tick
  · exact fun _ => ⟨entry.logged.keep (keep (by decide)) (keep (by decide)),
      last.freed,last.noRelease pos⟩
  intro j h
  unfold Kept at h
  rw [last.frame j h.1 (by omega) h.2.2.2.2.2]
  rw [entry.frame j (by omega) h.2.2.2.1 h.2.2.2.2.1 h.2.2.1]
  exact w.frame _ (by omega)

run_cmd do
  checkNativeProofAxioms ``released

end NativeProof.LocalCSecond.Remove
