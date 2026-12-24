import HeapABI

/-! Intra-instruction lifetimes in the isolated Sail probe.

Tick i names the state before event i. A successful allocation becomes
available at i+1 and a retirement at i prevents use from i+1 onward.
An in-place resize emits two events. The intervening tick cannot be
used to access either allocation. The lifetime, event and address-order
indexes are untrusted witnesses, checked in both directions.

The model includes all register rows and allocations named by guards
and allocator callbacks. The pre-existing external heap, the allocation
tags assigned by the monitor and the coverage of its hooks are inputs.
An observed lbits guard bounds the significant limbs it *could* read.
This does not give an instruction trace inside GMP. -/
namespace NiuePay.HeapTransient
open HeapLayout
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

structure History where
  count : Nat
  length : Nat
  initial : Nat
  lives : Nat → Nat
  events : Nat → Nat

structure Life where
  id : Nat
  base : Nat
  size : Nat
  gmp : Nat
  limit : Nat
  start : Nat
  stop : Nat
  deriving DecidableEq

structure Event where
  op : Nat
  id : Nat
  base : Nat
  size : Nat
  gmp : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq

def small (w shift : Nat) := (w >>> shift) % 65536
def life (h : History) (i : Nat) : Life :=
  let w := h.lives i
  ⟨field w 0,field w 1,field w 2,field w 3,field w 4,small w 320,small w 336⟩

def event (h : History) (i : Nat) : Event :=
  let w := h.events i
  ⟨field w 0,field w 1,field w 2,field w 3,field w 4,field w 5,field w 6,field w 7,field w 8⟩

def position (h : History) (i : Nat) := small (h.lives i) 352
def byAddress (h : History) (i : Nat) := life h (small (h.lives i) 368)
def primary (h : History) (i : Nat) := small (h.events i) 576
def dataIndex (h : History) (i : Nat) := small (h.events i) 592
def Active (r : Life) (tick : Nat) := r.start ≤ tick ∧ tick < r.stop
instance (r : Life) (t : Nat) : Decidable (Active r t) := by unfold Active; infer_instance

/-- Adjacent equal addresses share a reservation envelope, ordered by
lifetime. Different addresses must be separated by the entire envelope. -/
def Earlier (r s : Life) : Prop :=
  r.limit ≤ s.base ∨ (r.base = s.base ∧ r.limit ≤ s.limit ∧ r.stop ≤ s.start)

instance (r s : Life) : Decidable (Earlier r s) := by unfold Earlier; infer_instance

def Proper (r : Life) (h : History) :=
  0 < r.id ∧ 0 < r.base ∧ 0 < r.size ∧ r.base + r.size ≤ r.limit ∧ r.limit < 2^64 ∧
  r.gmp ≤ 1 ∧ r.start < r.stop ∧ r.stop ≤ h.length+1 ∧
  (r.start = 0 ↔ r.id ≤ h.initial)

instance (r : Life) (h : History) : Decidable (Proper r h) := by unfold Proper; infer_instance

def lifetime (h : History) (j : Nat) : Bool :=
  let r := life h j
  let create := event h (r.start-1)
  let drop := event h (r.stop-1)
  decide (Proper r h ∧
    (0 < r.start → primary h (r.start-1) = j ∧ (create.op = 0 ∨ create.op = 6)) ∧
    (r.stop ≤ h.length → primary h (r.stop-1) = j ∧ (drop.op = 1 ∨ drop.op = 5)) ∧
    position h j < h.count ∧ small (h.lives (position h j)) 368 = j ∧
    small (h.lives j) 368 < h.count ∧
    (j+1 < h.count → r.id < (life h (j+1)).id ∧ Earlier (byAddress h j) (byAddress h (j+1))))

def allocation (e : Event) (r : Life) :=
  r.id = e.id ∧ r.base = e.base ∧ r.size = e.size ∧ r.gmp = e.gmp

instance (e : Event) (r : Life) : Decidable (allocation e r) := by unfold allocation; infer_instance

/-- Header observations carry capacity, signed 32-bit size, limb ID and
limb address. A zero-capacity sentinel contributes neither ID nor address. -/
def Header (h : History) (i : Nat) (e : Event) : Prop :=
  let p := life h (dataIndex h i)
  e.a < 2^31 ∧ e.b < 2^32 ∧ HeapABI.GmpGuard (BitVec.ofNat 32 e.b) (BitVec.ofNat 32 e.a) ∧
  (if e.a = 0 then e.c = 0 ∧ e.d = 0
   else dataIndex h i < h.count ∧ Active p i ∧ p.gmp = 1 ∧
     p.id = e.c ∧ p.base = e.d ∧ p.size = e.a * 8 ∧ p.base % 8 = 0)

instance (h : History) (i : Nat) (e : Event) : Decidable (Header h i e) := by
  unfold Header; dsimp only; infer_instance

def operation (h : History) (i : Nat) : Bool :=
  let e := event h i
  let r := life h (primary h i)
  decide (primary h i < h.count ∧ allocation e r ∧
    (if e.op = 0 ∨ e.op = 6 then r.start = i+1 else Active r i) ∧
    (e.op = 1 ∨ e.op = 5 → r.stop = i+1) ∧
    (e.op = 5 → i+1 < h.length ∧ (event h (i+1)).op = 6 ∧ (event h (i+1)).gmp = e.gmp) ∧
    (e.op = 6 → 0 < i ∧ (event h (i-1)).op = 5) ∧
    (e.op = 2 → e.gmp = 0 ∧ e.a * e.b = e.size ∧ 0 < e.b ∧ e.c < e.a ∧ e.d = 0) ∧
    (e.op = 3 ∨ e.op = 4 → e.gmp = 0 ∧ e.size = 16 ∧ e.base % 8 = 0) ∧
    (e.op = 4 → Header h i e) ∧
    (e.op ≠ 2 → e.op ≠ 4 → e.a = 0 ∧ e.b = 0 ∧ e.c = 0 ∧ e.d = 0) ∧ e.op ≤ 6)

def acceptTrace (h : History) :=
  HeapLayout.all (lifetime h) h.count && HeapLayout.all (operation h) h.length

variable {h : History} {i j k t : Nat} {x y : Life}

theorem recorded (ok : acceptTrace h = true) (hi : i < h.length) :
    operation h i = true := every (Bool.and_eq_true_iff.mp ok).2 hi

theorem indexed (ok : acceptTrace h = true) (hj : j < h.count) :
    lifetime h j = true := every (Bool.and_eq_true_iff.mp ok).1 hj

theorem proper (ok : acceptTrace h = true) (hj : j < h.count) : Proper (life h j) h :=
  (of_decide_eq_true (indexed ok hj)).1

/-- No synthetic birth or retirement, including allocations absent at
both endpoints. Both bounds refer back to the original event array. -/
theorem endpoints (ok : acceptTrace h = true) (hj : j < h.count) :
    let r := life h j
    (0 < r.start → primary h (r.start-1) = j ∧
      ((event h (r.start-1)).op = 0 ∨ (event h (r.start-1)).op = 6)) ∧
    (r.stop ≤ h.length → primary h (r.stop-1) = j ∧
      ((event h (r.stop-1)).op = 1 ∨ (event h (r.stop-1)).op = 5)) := by
  have f := of_decide_eq_true (indexed ok hj)
  exact ⟨f.2.1,f.2.2.1⟩

private theorem ordered (ok : acceptTrace h = true) (lt : i < j) (hj : j < h.count) :
    (life h i).id < (life h j).id ∧ Earlier (byAddress h i) (byAddress h j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have entry := (of_decide_eq_true (indexed ok (show j < h.count by omega))).2.2.2.2.2
    have next := entry.2 hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with prior | rfl
    · obtain ⟨a,b⟩ := ih prior (by omega)
      refine ⟨Nat.lt_trans a next.1,?_⟩
      have mid : Proper (byAddress h j) h := proper ok entry.1
      have c := next.2
      unfold Earlier Proper at *
      omega
    · exact next

theorem unique (ok : acceptTrace h = true) (hi : i < h.count) (hj : j < h.count)
    (same : (life h i).id = (life h j).id) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact (Nat.ne_of_lt (ordered ok lt hj).1 same).elim
  · exact eq
  · exact (Nat.ne_of_lt (ordered ok gt hi).1 same.symm).elim

private theorem address (ok : acceptTrace h = true) (hi : i < h.count) :
    position h i < h.count ∧ byAddress h (position h i) = life h i := by
  have f := (of_decide_eq_true (indexed ok hi)).2.2.2
  exact ⟨f.1,by rw [byAddress,f.2.1]⟩

theorem separate (ok : acceptTrace h = true) (hi : i < h.count) (hj : j < h.count)
    (diff : i ≠ j) (left : Active (life h i) t) (right : Active (life h j) t) :
    (life h i).base + (life h i).size ≤ (life h j).base ∨
    (life h j).base + (life h j).size ≤ (life h i).base := by
  obtain ⟨a,ea⟩ := address ok hi
  obtain ⟨b,eb⟩ := address ok hj
  have pi := proper ok hi
  have pj := proper ok hj
  rcases Nat.lt_trichotomy (position h i) (position h j) with lt | eq | gt
  · have f := (ordered ok lt b).2
    rw [ea,eb] at f
    unfold Proper Active Earlier at *
    omega
  · rw [eq,eb] at ea
    exact (diff (unique ok hi hj (congrArg Life.id ea.symm))).elim
  · have f := (ordered ok gt a).2
    rw [ea,eb] at f
    unfold Proper Active Earlier at *
    omega

/-- Link a register snapshot to the lifetime table, using one auxiliary
16-bit index per row. Initial and final row orders may differ. -/
def reference (h : History) (closing : Bool) (j : Nat) :=
  small (h.lives j) (if closing then 400 else 384)

def linked (h : History) (table : Table) (closing : Bool) (j : Nat) : Bool :=
  let k := reference h closing j
  let r := row table j
  let p := life h k
  decide (k < h.count ∧ Active p (if closing then h.length else 0) ∧
    p.id = r.id ∧ p.base = r.base ∧ p.size = r.size ∧ p.gmp = (if r.kind = 3 then 1 else 0))

def snapshots (h : History) (old new : Table) :=
  HeapLayout.all (linked h old false) old.count && HeapLayout.all (linked h new true) new.count

/-- Permission is indexed by allocation identity, never by the numeric
address alone. Bounds refer to the allocation, not initialization. -/
def Permit (h : History) (tick id addr bytes : Nat) : Prop :=
  ∃ j, j < h.count ∧ Active (life h j) tick ∧ (life h j).id = id ∧
    0 < bytes ∧ (life h j).base ≤ addr ∧ addr + bytes ≤ (life h j).base + (life h j).size

variable {id a n : Nat}

theorem noWrap (ok : acceptTrace h = true) (hit : Permit h t id a n) (hk : k < n) :
    (BitVec.ofNat 64 a + BitVec.ofNat 64 k).toNat = a+k ∧ a+k < 2^64 := by
  obtain ⟨j,hj,_,_,_,_,endBound⟩ := hit
  have limits := proper ok hj
  unfold Proper at limits
  have bound : a+k < 2^64 := by omega
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show a < 2^64 by omega),Nat.mod_eq_of_lt (show k < 2^64 by omega),
      Nat.mod_eq_of_lt bound]
  exact ⟨rfl,bound⟩

theorem disjoint {id' b m : Nat} (ok : acceptTrace h = true)
    (left : Permit h t id a n) (right : Permit h t id' b m) (diff : id ≠ id')
    (hi : i < n) (hk : k < m) : a+i ≠ b+k := by
  obtain ⟨p,hp,act,rfl,_,_,_⟩ := left
  obtain ⟨q,hq,live,rfl,_,_,_⟩ := right
  have f := separate ok hp hq (fun eq => diff (eq ▸ rfl)) act live
  omega

theorem current (ok : acceptTrace h = true) (hi : i < h.length)
    (notNew : (event h i).op ≠ 0 ∧ (event h i).op ≠ 6) :
    Permit h i (event h i).id (event h i).base (event h i).size := by
  have f := of_decide_eq_true (recorded ok hi)
  have active := f.2.2.1
  rw [if_neg (not_or.mpr notNew)] at active
  have p := proper ok f.1
  obtain ⟨idEq,baseEq,sizeEq,_⟩ := f.2.1
  exact ⟨_,f.1,active,idEq,sizeEq ▸ p.2.2.1,Nat.le_of_eq baseEq,by rw [baseEq,sizeEq]; exact Nat.le_refl _⟩

theorem vector (ok : acceptTrace h = true) (hi : i < h.length) (op : (event h i).op = 2) :
    let e := event h i
    Permit h i e.id (e.base + e.c*e.b) e.b ∧ e.gmp = 0 := by
  obtain ⟨p,hp,active,eq,_,lo,up⟩ := current ok hi (by omega)
  obtain ⟨domain,capacity,nz,lt,_⟩ := (of_decide_eq_true (recorded ok hi)).2.2.2.2.2.2.1 op
  have bound := Nat.mul_le_mul_right (event h i).b lt
  rw [Nat.succ_mul,capacity] at bound
  exact ⟨⟨p,hp,active,eq,nz,Nat.le_trans lo (Nat.le_add_right _ _),by omega⟩,domain⟩

theorem header (ok : acceptTrace h = true) (hi : i < h.length)
    (op : (event h i).op = 3 ∨ (event h i).op = 4) :
    let e := event h i
    Permit h i e.id e.base 16 ∧ e.gmp = 0 ∧ e.base % 8 = 0 := by
  obtain ⟨domain,sz,al⟩ := (of_decide_eq_true (recorded ok hi)).2.2.2.2.2.2.2.1 op
  exact ⟨sz ▸ current ok hi (by omega),domain,al⟩

theorem sentinel (ok : acceptTrace h = true) (hi : i < h.length)
    (op : (event h i).op = 4) (zero : (event h i).a = 0) :
    let e := event h i
    e.c = 0 ∧ e.d = 0 ∧ (BitVec.ofNat 32 e.b).toInt.natAbs = 0 := by
  obtain ⟨_,_,guard,tail⟩ := (of_decide_eq_true (recorded ok hi)).2.2.2.2.2.2.2.2.1 op
  rw [if_pos zero] at tail
  exact ⟨tail.1,tail.2,HeapABI.empty guard (by rw [zero]; decide)⟩

/-- Each significant limb covered by a guarded integer is in a live,
aligned GMP allocation disjoint from the live header itself. -/
theorem limb (ok : acceptTrace h = true) (hi : i < h.length)
    (op : (event h i).op = 4) (within : k < (BitVec.ofNat 32 (event h i).b).toInt.natAbs) :
    let e := event h i
    Permit h i e.c (e.d + k*8) 8 ∧ e.c ≠ e.id ∧ e.d % 8 = 0 := by
  have nz : (event h i).a ≠ 0 := by
    intro z
    have empty := (sentinel ok hi op z).2.2
    omega
  obtain ⟨cap,_,guard,tail⟩ := (of_decide_eq_true (recorded ok hi)).2.2.2.2.2.2.2.2.1 op
  rw [if_neg nz] at tail
  obtain ⟨bound,active,gmp,ids,base,sz,al⟩ := tail
  have limit := (HeapABI.magnitude guard).2.1
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (event h i).a < 2^32 by omega)] at limit
  refine ⟨⟨_,bound,active,ids,by decide,by omega,by omega⟩,?_,base ▸ al⟩
  intro eq
  have f := of_decide_eq_true (recorded ok hi)
  have same := unique ok bound f.1 (ids.trans (eq.trans f.2.1.1.symm))
  rw [same,f.2.1.2.2.2,(header ok hi (.inr op)).2.1] at gmp
  contradiction

theorem expired (ok : acceptTrace h = true) (hi : i < h.length)
    (op : (event h i).op = 1 ∨ (event h i).op = 5) (later : i < t) :
    ¬ Permit h t (event h i).id a n := by
  have f := of_decide_eq_true (recorded ok hi)
  have stop := f.2.2.2.1 op
  rintro ⟨j,hj,active,eq,_⟩
  rw [unique ok f.1 hj (f.2.1.1.trans eq.symm)] at stop
  exact (Nat.not_le_of_lt active.2) (stop ▸ later)

/-- The new identity grants no permission until its allocation returns. -/
theorem unborn (ok : acceptTrace h = true) (hi : i < h.length)
    (op : (event h i).op = 0 ∨ (event h i).op = 6) (earlier : t ≤ i) :
    ¬ Permit h t (event h i).id a n := by
  have f := of_decide_eq_true (recorded ok hi)
  have start := f.2.2.1
  rw [if_pos op] at start
  rintro ⟨j,hj,active,eq,_⟩
  rw [unique ok f.1 hj (f.2.1.1.trans eq.symm)] at start
  have f := active.1
  omega

theorem resize (ok : acceptTrace h = true) (hi : i < h.length) (op : (event h i).op = 5) :
    let old := event h i
    let fresh := event h (i+1)
    fresh.op = 6 ∧ old.id ≠ fresh.id ∧
    (∀ addr bytes, ¬ Permit h (i+1) old.id addr bytes ∧ ¬ Permit h (i+1) fresh.id addr bytes) ∧
    Permit h (i+2) fresh.id fresh.base fresh.size := by
  obtain ⟨len,claim,_⟩ := (of_decide_eq_true (recorded ok hi)).2.2.2.2.1 op
  have f := of_decide_eq_true (recorded ok len)
  have r := proper ok f.1
  have start := f.2.2.1
  rw [if_pos (Or.inr claim)] at start
  obtain ⟨eq,base,sz,_⟩ := f.2.1
  have active : Active (life h (primary h (i+1))) (i+2) :=
    ⟨Nat.le_of_eq start, start ▸ r.2.2.2.2.2.2.1⟩
  refine ⟨claim,?_,fun _ _ => ⟨expired ok hi (.inr op) (by omega),
      unborn ok len (.inr claim) (by omega)⟩,
      ⟨_,f.1,active,eq,sz ▸ r.2.2.1,Nat.le_of_eq base,by rw [base,sz]; exact Nat.le_refl _⟩⟩
  intro same
  have hit := current ok hi (by omega)
  rw [same] at hit
  exact unborn ok len (.inr claim) (by omega) hit

theorem persistent {old new : Table} (ok : acceptTrace h = true)
    (bound : snapshots h old new = true) (hi : i < old.count) (hj : j < new.count)
    (same : (row old i).id = (row new j).id) (le : t ≤ h.length) :
    Permit h t (row old i).id (row old i).base (row old i).size := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp bound
  obtain ⟨a,init,eq,base,sz,_⟩ := of_decide_eq_true (every left hi)
  obtain ⟨b,last,eq',_⟩ := of_decide_eq_true (every right hj)
  rw [← unique ok a b (eq.trans (same.trans eq'.symm))] at last
  have live : Active (life h (reference h false i)) t :=
    ⟨Nat.le_trans init.1 (Nat.zero_le _),Nat.lt_of_le_of_lt le last.2⟩
  exact ⟨_,a,live,eq,sz ▸ (proper ok a).2.2.1,Nat.le_of_eq base,by rw [base,sz]; exact Nat.le_refl _⟩

#print axioms recorded
#print axioms indexed
#print axioms proper
#print axioms endpoints
#print axioms unique
#print axioms separate
#print axioms noWrap
#print axioms disjoint
#print axioms current
#print axioms vector
#print axioms header
#print axioms sentinel
#print axioms limb
#print axioms expired
#print axioms unborn
#print axioms resize
#print axioms persistent
end NiuePay.HeapTransient
