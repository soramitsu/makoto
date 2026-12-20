import HeapFirst
import HeapWatchData

/-! The isolated first-step probe records 76 allocator and API
observations. Slots are checked against a focused view of the two
changing limb arrays only. The data at CLAIM identify a reservation.
The zero placeholders there do not describe the unpublished header.
This proof does not infer the operations performed inside GMP. -/
namespace NiuePay.HeapWatch
open HeapWatchData HeapFirstData HeapFirst
open HeapSafety HeapLayout
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 40000

def column (i k : Nat) := (raw >>> (512*i+64*k)) % 2^64

structure Event where
  tag : Nat
  id : Nat
  capacity : Nat
  used : Nat
  low : Nat
  argument : Nat
  deriving DecidableEq

def read (i : Nat) : Event :=
  ⟨column i 0,column i 1,column i 2,column i 3,column i 4,column i 5⟩

def expected (i : Nat) : Event :=
  if i = 0 then ⟨0,61940,8,0,0,0⟩
  else if i < 6 then ⟨10,0,0,0,0,61910⟩
  else if i < 71 then ⟨10,76246,8,1,16777216,61910⟩
  else if i = 71 then ⟨5,61940,8,0,0,1⟩
  else if i = 72 then ⟨6,61940,8,0,0,16⟩
  else if i = 73 then ⟨7,76253,16,0,0,8⟩
  else if i = 74 then ⟨8,76253,16,1,1,0⟩
  else ⟨9,76253,16,1,1,0⟩

def checked (i : Nat) : Bool :=
  let e := read i
  decide (e = expected i ∧
    (i+1 < 76 → column i 6 ≤ column (i+1) 6 ∧ column i 7 ≤ column (i+1) 7) ∧
    (i ≠ 73 → HeapABI.GmpGuard (BitVec.ofNat 32 e.used) (BitVec.ofNat 32 (e.capacity/8)) ∧
      e.used * 8 ≤ e.capacity))

theorem complete : raw < 2^(512*76) ∧ HeapLayout.all checked 76 = true := by decide +kernel

theorem entry {i : Nat} (hi : i < 76) : read i = expected i :=
  (of_decide_eq_true (every complete.2 hi)).1

theorem clocks :
    column 0 6 = 6747 ∧ column 0 7 = 176421 ∧ column 75 6 = 6932 ∧ column 75 7 = 179253 ∧
    ∀ i, i+1 < 76 → column i 6 ≤ column (i+1) 6 ∧ column i 7 ≤ column (i+1) 7 := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  intro i hi
  exact (of_decide_eq_true (every complete.2 (i := i) (by omega))).2.1 hi

theorem arithmetic {i : Nat} (hi : i < 76) (published : i ≠ 73) :
    HeapABI.GmpGuard (BitVec.ofNat 32 (read i).used) (BitVec.ofNat 32 ((read i).capacity/8)) ∧
    (read i).used * 8 ≤ (read i).capacity :=
  (of_decide_eq_true (every complete.2 hi)).2.2 published

theorem update :
    (read 71).low + (read 71).argument = (read 74).low ∧
    (read 72).id = small.id ∧ (read 73).id = grown.id ∧
    (read 72).argument = (read 73).capacity ∧ (read 73).argument = (read 72).capacity ∧
    (read 74).low = (read 75).low ∧ (read 75).low = 1 ∧
    (read 75).used = 1 ∧ (read 75).capacity = 16 := by decide

/-- Every physical-count observation names the live 16-byte header.
Its identity, parent, and full header range survive the first step. -/
theorem physical {i : Nat} (hi : i < 76) (guard : (read i).tag = 10) :
    (read i).argument = (row old 1431).id ∧
    row old 1431 = row new 1431 ∧
    (row new 1431).parent = 854 ∧ counter.parent = 1432 ∧
    redeem (regions old) 853 (read i).argument (row old 1431).base 16 =
      some (row old 1431).base ∧
    redeem (regions new) 853 (read i).argument (row new 1431).base 16 =
      some (row new 1431).base := by
  have id : (read i).argument = 61910 := by
    rw [entry hi] at guard ⊢
    unfold expected at guard ⊢
    repeat' split at guard
    all_goals simp_all <;> split <;> rfl
  rw [id]
  refine ⟨by decide,by decide,by decide,by decide,?_,?_⟩
  · exact HeapProvenance.authorized (t := old) (i := 1431)
      (HeapObserved.layout (by decide)) (by decide)
  · exact HeapProvenance.authorized (t := new) (i := 1431)
      (HeapObserved.layout (by decide)) (by decide)

/-- The two tracked allocations at each observation. RELEASE still
observes the old allocation. CLAIM occurs after the allocator returns. -/
def stagesAt (i : Nat) : List Region :=
  if i < 6 then [small] else if i < 73 then [small,counter] else [grown,counter]

private theorem pair {a b : Region} (ha : Good a) (hb : Good b)
    (sep : Apart a b) (ids : a.id ≠ b.id) : Valid [a,b] := by
  constructor
  · intro r h
    simp at h
    rcases h with rfl | rfl <;> assumption
  · intro x hx y hy ne
    simp at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (ne rfl).elim
    · exact sep
    · exact sep.symm
    · exact (ne rfl).elim
  · intro x hx y hy eq
    simp at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact (ids eq).elim
    · exact (ids eq.symm).elim
    · rfl

theorem stages (i : Nat) : Valid (stagesAt i) := by
  unfold stagesAt
  split
  · constructor
    · intro r mem
      rw [List.mem_singleton.mp mem]
      decide
    · intro x hx y hy ne
      exact (ne ((List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm)).elim
    · intro x hx y hy _
      exact (List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm
  · split <;> exact pair (by decide) (by decide) (by unfold Apart; decide) (by decide)

def originOf (i : Nat) := if (read i).tag = 10 then 853 else 1319
def pointer (i : Nat) := if (read i).tag = 10 then countAddress else cycleAddress

theorem ranges {i : Nat} (hi : i < 76) (used : 0 < (read i).used) :
    (6 ≤ i ∧ i < 71) ∨ i = 74 ∨ i = 75 := by
  rw [entry hi] at used
  unfold expected at used
  repeat' split at used
  all_goals simp at used <;> omega

/-- Every nonempty measured value consists of a single readable limb.
Zero-capacity sentinels and the allocator's unpublished claim read none. -/
theorem resident {i k : Nat} (hi : i < 76) (idx : k < (read i).used) :
    redeem (stagesAt i) (originOf i) (read i).id (pointer i+k*8) 8 =
      some (pointer i+k*8) := by
  have cases := ranges hi (by omega)
  unfold originOf pointer stagesAt
  rw [entry hi] at idx ⊢
  rcases cases with physical | rfl | rfl
  · have e : expected i = ⟨10,76246,8,1,16777216,61910⟩ := by
      unfold expected
      rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    rw [e] at idx ⊢
    rw [if_neg (by omega : ¬ i < 6),if_pos (by omega : i < 73)]
    have zero : k = 0 := by change k < 1 at idx; omega
    subst k; decide
  · have zero : k = 0 := by change k < 1 at idx; omega
    subst k; decide
  · have zero : k = 0 := by change k < 1 at idx; omega
    subst k; decide

theorem stale {i : Nat} (afterClaim : 73 ≤ i) (a n : Nat) :
    redeem (stagesAt i) 1319 61940 a n = none := by
  unfold stagesAt
  rw [if_neg (by omega),if_neg (by omega)]
  apply HeapSafety.retired
  intro r mem
  simp at mem
  rcases mem with rfl | rfl <;> decide

theorem disjoint {i : Nat} (hi : i < 76) (used : 0 < (read i).used)
    {owner addr n a j k : Nat} (other : resolve (stagesAt i) owner addr n = some a)
    (different : originOf i ≠ owner) (hj : j < n) (hk : k < 8) :
    pointer i+k ≠ a+j := by
  have hit := live (resident hi used)
  simp only [Nat.zero_mul,Nat.add_zero] at hit
  exact HeapSafety.disjoint (stages i) hit other different hk hj

#print axioms complete
#print axioms entry
#print axioms clocks
#print axioms arithmetic
#print axioms update
#print axioms physical
#print axioms stages
#print axioms ranges
#print axioms resident
#print axioms stale
#print axioms disjoint
end NiuePay.HeapWatch
