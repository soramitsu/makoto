import ContinuousRetail
import HiddenState
import RetailBoot

/-! Decode the retail adapter's counters and its twelve initialized block
descriptors. This models the checked adapter observations. It does not
implement an Arm address translation walk. The bridge must account for
changes at the physical-byte level, even inside a checkpoint interval. -/
namespace NiuePay.RetailMonitor
open SegmentReplay (Addr Machine)
open SegmentRetail (offset onStack onResult)
open ContinuousRetail (Trace Writes)
open RetailBoot (samples initial deviations descriptors spans)
set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev Field := Fin 44
abbrev TableByte := Fin 96
abbrev State := Field → Nat
abbrev Table := TableByte → Nat
def baseline (r : Field) := initial.getD r 0
def boot (i : TableByte) := descriptors.getD i 0
def address (i : TableByte) : Addr := BitVec.ofNat 64 (0x40000020+i.val)

/-- The monitor samples once before execution and after every step.
The encoded order includes all non-NZCV fields of the pinned PSTATE. -/
theorem layout :
    samples = offset 33 + 1 ∧ initial.length = 44 ∧ deviations.length = 44 ∧
    descriptors.length = 96 ∧ spans.length = 13 ∧
    spans[0]? = some (0x30ffff000,4096) ∧ spans[1]? = some (0x330000fa0,96) ∧
    spans[4]? = some (0x100174000,537352) ∧
    baseline 6 = 0 ∧ baseline 27 = 0 ∧ baseline 34 = 0x280993519 ∧
    baseline 35 = 0x30d00805 ∧ baseline 39 = 128 ∧ baseline 40 = 0x40000000 ∧
    baseline 41 = 0 ∧ baseline 42 = 32 ∧ baseline 43 = 0 ∧
    ∀ r : Field, deviations.getD r.val 1 = 0 := by decide

def area (i : Fin 13) := spans.getD i.val (0,0)

theorem geometry :
    area 2 = (0x320000000,8) ∧ area 3 = (0x320002000,192) ∧
    (∀ c : Fin 8, area ⟨5+c.val,by omega⟩ =
      ((RetailColumns.bases c).toNat,1000000 * BlockedColumns.stride c)) ∧
    (∀ i : Fin 13, 2^32 ≤ (area i).1 ∧ (area i).2 ≠ 0 ∧
      (area i).1 + (area i).2 ≤ 2^34) ∧
    ∀ i j : Fin 13, i ≠ j → (area i).1 + (area i).2 ≤ (area j).1 ∨
      (area j).1 + (area j).2 ≤ (area i).1 := by decide

theorem disjoint {i j : Fin 13} {p : Nat}
    (left : (area i).1 ≤ p ∧ p < (area i).1 + (area i).2)
    (right : (area j).1 ≤ p ∧ p < (area j).1 + (area j).2) : i = j := by
  apply Classical.byContradiction
  intro neq
  have := geometry.2.2.2.2 i j neq
  omega

def count (f : Nat → Nat) (base : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (count f base n + (if f n = base then 0 else 1)) % 2^64

theorem counter {f : Nat → Nat} {base n : Nat} (small : n < 2^64) :
    count f base n ≤ n ∧ (count f base n = 0 ↔ ∀ j, j < n → f j = base) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    obtain ⟨bound,zero⟩ := ih (by omega)
    rw [count, Nat.mod_eq_of_lt (by split <;> omega)]
    constructor
    · split <;> omega
    constructor
    · intro h j hj
      have last : f n = base := by split at h <;> simp_all
      rw [if_pos last,Nat.add_zero] at h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with earlier | rfl
      · exact zero.mp h j earlier
      · exact last
    · intro h
      rw [if_pos (h n (by omega)),Nat.add_zero]
      exact zero.mpr fun j hj => h j (by omega)

def Matches (controls : Nat → State) : Prop :=
  ∀ r, count (fun j => controls j r) (baseline r) samples = deviations.getD r.val 1

theorem unchanged {controls : Nat → State} (monitored : Matches controls)
    {j : Nat} (hj : j ≤ offset 33) : controls j = baseline := by
  have zero : ∀ r : Field, deviations.getD r.val 1 = 0 := by decide
  funext r
  exact (counter (n := samples) (f := fun k => controls k r) (base := baseline r)
    (by decide)).2.mp ((monitored r).trans (zero r)) j (by rw [layout.1]; omega)

/-- Little-endian reassembly from the 96 bytes at TTBR0+32. -/
def word (t : Table) (i : Fin 12) : Nat :=
  ((List.finRange 8).map (fun j =>
    t ⟨8*i.val+j.val,by omega⟩ <<< (8*j.val))).sum

def descriptor (index : Nat) : Nat :=
  (index <<< 30) ||| 0x741 ||| (1 <<< 53) ||| (if index = 4 then 0x80 else 1 <<< 54)

def block (d : Nat) := d / 2^30 % 2^10
def writable (d : Nat) := !d.testBit 7
def executable (d : Nat) := !d.testBit 54

theorem entries : ∀ i : Fin 12,
    word boot i = descriptor (i.val+4) ∧
    block (word boot i) = i.val+4 ∧ word boot i % 4 = 1 ∧
    (word boot i).testBit 6 = true ∧ (word boot i).testBit 10 = true ∧
    (word boot i).testBit 53 = true ∧
    writable (word boot i) = decide (i.val ≠ 0) ∧
    executable (word boot i) = decide (i.val = 0) := by decide

def index (a : Nat) (lo : 2^32 ≤ a) (hi : a < 2^34) : Fin 12 :=
  ⟨a / 2^30 - 4, by omega⟩

def translate (t : Table) (a : Nat) (lo : 2^32 ≤ a) (hi : a < 2^34) :=
  block (word t (index a lo hi)) * 2^30 + a % 2^30

theorem mapping (a : Nat) (lo : 2^32 ≤ a) (hi : a < 2^34) :
    translate boot a lo hi = a ∧
    writable (word boot (index a lo hi)) = decide (a ≥ 5*2^30) ∧
    executable (word boot (index a lo hi)) = decide (a < 5*2^30) := by
  obtain ⟨_,base,_,_,_,_,w,x⟩ := entries (index a lo hi)
  rw [translate,base,w,x]
  simp only [index]
  refine ⟨by omega,?_,?_⟩ <;> apply Bool.eq_iff_iff.mpr <;>
    rw [decide_eq_true_eq,decide_eq_true_eq] <;> omega

theorem image {p : Nat} (inside : 0x100174000 ≤ p ∧ p < 0x1001baa48) :
    ∃ lo hi, translate boot p lo hi = p ∧
      writable (word boot (index p lo hi)) = false ∧
      executable (word boot (index p lo hi)) = true := by
  have lo : 2^32 ≤ p := by omega
  have hi : p < 2^34 := by omega
  obtain ⟨same,w,x⟩ := mapping _ lo hi
  exact ⟨lo,hi,same,w.trans (decide_eq_false (by omega)),x.trans (decide_eq_true (by omega))⟩

/-- The trace monitor permits only stack writes, then result writes in
the final caller interval. The other data blocks are writable by their
descriptor, and kept immutable by the stronger trace check. -/
def permitted (j : Nat) (p : Addr) : Prop :=
  (0x30ffff000 ≤ p.toNat ∧ p.toNat < 0x310000000) ∨
  (20069945 ≤ j ∧ 0x330000fa0 ≤ p.toNat ∧ p.toNat < 0x330001000)

theorem tableBytes (i : TableByte) :
    HiddenState.Protected (.physical (address i)) ∧ ∀ j, ¬permitted j (address i) := by
  simp only [HiddenState.Protected,permitted,address,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  constructor
  · omega
  · intro j; omega

theorem storeRegion {j : Nat} {p : Addr} (allowed : permitted j p) :
    ∃ lo hi, translate boot p.toNat lo hi = p.toNat ∧
      writable (word boot (index p.toNat lo hi)) = true ∧
      executable (word boot (index p.toNat lo hi)) = false := by
  unfold permitted at allowed
  have lo : 2^32 ≤ p.toNat := by omega
  have hi : p.toNat < 2^34 := by omega
  obtain ⟨same,w,x⟩ := mapping _ lo hi
  exact ⟨lo,hi,same,w.trans (decide_eq_true (by omega)),x.trans (decide_eq_false (by omega))⟩

variable {S : Type} {m : Machine S} {s : S} {states : Nat → S}
variable {store : Nat → Addr → Prop} {ctrl : S → State} {table : S → Table}

/-- The monitor must describe one execution. The relation between the
external instrumentation and these events is a separate obligation. -/
structure Record (m : Machine S) (s : S) (states : Nat → S)
    (ctrl : S → State) (table : S → Table) (store : Nat → Addr → Prop) : Prop where
  first : states 0 = s
  setup : table s = boot
  next : ∀ j, j < offset 33 → m.step (states j) = some (states (j+1))
  counters : Matches (fun j => ctrl (states j))
  changed : ∀ j, j < offset 33 → ∀ a,
    (m.view (states (j+1))).mem a ≠ (m.view (states j)).mem a → store j a
  physical : ∀ j, j < offset 33 → ∀ i,
    table (states (j+1)) i ≠ table (states j) i → store j (address i)
  mask : ∀ j, j < offset 33 → ∀ a, store j a → permitted j a

theorem configuration (r : Record m s states ctrl table store) {j : Nat} (hj : j ≤ offset 33) :
    ctrl (states j) = baseline ∧ table (states j) = boot := by
  refine ⟨unchanged r.counters hj,?_⟩
  induction j with
  | zero => rw [r.first,r.setup]
  | succ k ih =>
    refine Eq.trans ?_ (ih (by omega))
    funext i
    exact Classical.byContradiction fun diff =>
      (tableBytes i).2 k (r.mask k hj _ (r.physical k hj i diff))

theorem writes (r : Record m s states ctrl table store) : Writes m states store := by
  refine ⟨r.changed,?_⟩
  intro j hj a ha
  rw [ContinuousRetail.offsets.2.1]
  exact r.mask j hj a ha

theorem trajectory (r : Record m s states ctrl table store)
    (domain : ∀ u, ctrl u = baseline → table u = boot → m.allowed u) : Trace m s states := by
  refine ⟨r.first,?_,r.next⟩
  intro j hj
  exact domain _ (configuration r hj).1 (configuration r hj).2

theorem controls : count (fun _ => 0) 0 3 = 0 ∧
    count (fun j => if j = 1 then 1 else 0) 0 3 = 1 ∧
    ¬permitted 20069944 0x330000fa0 ∧ permitted 20069945 0x330000fa0 ∧
    ¬permitted 20069979 0x100177628 := by
  simp [count,permitted]

#print axioms layout
#print axioms geometry
#print axioms disjoint
#print axioms counter
#print axioms unchanged
#print axioms entries
#print axioms mapping
#print axioms image
#print axioms tableBytes
#print axioms storeRegion
#print axioms configuration
#print axioms writes
#print axioms trajectory
#print axioms controls
end NiuePay.RetailMonitor
