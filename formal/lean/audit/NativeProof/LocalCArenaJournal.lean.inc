import LocalCArenaCapture
import LocalCCleanupOutcome

/-!
The first System refusal allocates in input order, then releases in
the same order. Empty arguments create neither event. All addresses
are historical integer values. No payload is read during reporting.
-/
namespace NativeProof.LocalCArena
open LocalCFrame (Memory Visible Byte)
open LocalCPrepare (count used event heap Same)
open LocalCCleanup (Outcome)
open LocalCTest (word)

def extent (key val : List Byte) (i : Nat) :=
  if i < used 0 key then key.length else val.length

def Allocations (m : Memory) (key val : List Byte) :=
  ∀ i, i < count key val → Entry m i 65 i (extent key val i)

structure Line where
  op : Byte
  index : Nat
  size : Nat
  deriving DecidableEq

def line (key val : List Byte) (t : Nat) : Line :=
  let n := count key val
  let i := if t < n then t else t-n
  ⟨if t < n then 65 else 70,i,extent key val i⟩

def rows (key val : List Byte) :=
  (List.range (count key val + count key val)).map (line key val)

structure Journal (v : Visible) (m : Memory) (key val : List Byte) : Prop where
  tick : word v m 888 8 = some (count key val + count key val)
  bound : count key val ≤ 2
  records : ∀ t, t < count key val + count key val →
    let e := line key val t
    Entry m t e.op e.index e.size ∧ e.index < 2 ∧ e.size ≤ 8

variable {v : Visible} {m u : Memory} {key val : List Byte}

theorem Allocations.keep (a : Allocations m key val)
    (same : ∀ i, i < count key val → Same m u (event i) 32) :
    Allocations u key val := fun i hi => (a i hi).keep (same i hi)

theorem releases (done : Outcome v m key val) (i : Nat) (lt : i < count key val) :
    Entry m (count key val+i) 70 i (extent key val i) := by
  by_cases first : i < used 0 key
  · have ne : key ≠ [] := by intro h; simp [used,h] at first
    rw [extent,if_pos first]
    rw [used,if_neg ne] at first
    have eq : i = 0 := by omega
    subst i
    exact ⟨(done.keyGone ne).1.tag,(done.keyGone ne).1.data⟩
  · have ne : val ≠ [] := by
      intro h
      rw [count,used,if_pos h] at lt
      exact first lt
    rw [count,used,if_neg ne] at lt
    rw [extent,if_neg first,show i = used 0 key by omega]
    exact ⟨(done.valGone ne).1.tag,(done.valGone ne).1.data⟩

theorem journal (done : Outcome v m key val) (alloc : Allocations m key val)
    (bk : key.length ≤ 8) (bv : val.length ≤ 8) : Journal v m key val := by
  have bound : count key val ≤ 2 := by cases key <;> cases val <;> simp [count,used]
  refine ⟨done.tick,bound,?_⟩
  intro t ht
  by_cases live : t < count key val
  · simp only [line,if_pos live]
    exact ⟨alloc t live,by omega,by unfold extent; split <;> assumption⟩
  · simp only [line,if_neg live]
    have h := releases done (t-count key val) (by omega)
    rw [Nat.add_sub_of_le (by omega : count key val ≤ t)] at h
    exact ⟨h,by omega,by unfold extent; split <;> assumption⟩

theorem Journal.keep (h : Journal v m key val) (tick : Same m u 888 8)
    (records : Same m u 4400 128) : Journal v u key val := by
  refine ⟨tick.wordAt h.tick,h.bound,?_⟩
  intro t ht
  obtain ⟨e,a,b⟩ := h.records t ht
  refine ⟨e.keep ?_,a,b⟩
  intro j hj
  have bound := h.bound
  unfold event
  rw [Nat.add_assoc]
  exact records _ (by omega)

run_cmd do
  checkNativeProofAxioms ``Allocations.keep
  checkNativeProofAxioms ``releases
  checkNativeProofAxioms ``journal
  checkNativeProofAxioms ``Journal.keep

end NativeProof.LocalCArena
