import HeapObserved
import HeapPrefixChecks

/-! The complete isolated entry probe. A clock index counts the
uncompressed allocator events and distinct guard anchors preceding a
position. Any additional guards in a chunk share its post-anchor clock.
Offsets count all raw events, including the adapter's 64 guards per step. -/
namespace NiuePay.HeapPrefixRun
open HeapLayout (all every row)
open HeapTransient HeapPrefix HeapPrefixData HeapPrefixIndex
open HeapPrefixChecks (checked complete)
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 100000000

def old := HeapObserved.atSample 0
def new := HeapObserved.atSample 1
def start (k : Nat) := small (cuts k) 0
def model (k : Nat) := small (cuts k) 16
def finish (k : Nat) := small (cuts k) 32
def raw (k p : Nat) := (cuts k >>> p) % (2^32)
def pc (k : Nat) := (cuts k >>> 144) % (2^64)
def word (k : Nat) := raw k 208

def interval (k : Nat) :=
  decide (start k < model k ∧ model k < finish k ∧ finish k ≤ trace.length ∧
    offset trace wire (start k) = raw k 48 ∧
    offset trace wire (model k) = raw k 80 ∧
    offset trace wire (finish k) = raw k 112 ∧ raw k 112 = raw k 80 + 64 ∧
    pc k % 4 = 0 ∧ word k ≠ 0 ∧
    (k+1 < 96 → finish k = start (k+1)))

theorem schedule :
    wire.length = 442036 ∧ trace.length = 31520 ∧ trace.count = 12483 ∧
    start 0 = 0 ∧ model 0 = 1393 ∧ raw 0 80 = 3890 ∧ finish 95 = trace.length ∧
    pc 0 = 0x100177628 ∧ word 0 = 0xd10083ff ∧ all interval 96 = true := by decide +kernel

theorem coverage {r : Nat} (hr : r < 442036) :
    ∃ i, At trace wire r i ∧ ∀ j, At trace wire r j → i = j := by
  obtain ⟨i,a⟩ := covers complete hr
  exact ⟨i,a,fun _ b => HeapPrefix.unique complete a b⟩

/-- The raw ranges are contiguous across all 96 calls, including their
register sampling. No repeated guard can fall between two steps. -/
theorem spans {r : Nat} (hr : r < 442036) :
    ∃ k, k < 96 ∧ raw k 48 ≤ r ∧ r < raw k 112 := by
  have slices : all interval 96 = true := schedule.2.2.2.2.2.2.2.2.2
  have first : raw 0 48 = 0 := by decide +kernel
  have last : raw 95 112 = 442036 := by decide +kernel
  have go (j : Nat) (hj : j < 96) (lt : r < raw j 112) :
      ∃ k, k < 96 ∧ raw k 48 ≤ r ∧ r < raw k 112 := by
    induction j with
    | zero => exact ⟨0,hj,by omega,lt⟩
    | succ j ih =>
      by_cases earlier : r < raw j 112
      · exact ih (by omega) earlier
      obtain ⟨_,_,_,_,_,left,_,_,_,next⟩ :=
        of_decide_eq_true (every slices (show j < 96 by omega))
      have right := (of_decide_eq_true (every slices hj)).2.2.2.1
      rw [next hj] at left
      exact ⟨j+1,hj,by omega,lt⟩
  exact go 95 (by decide) (by omega)

theorem guards {r i : Nat} (a : At trace wire r i) :
    let e := observed trace wire r i
    let t := tick trace wire r i
    (e.op = 2 → Permit trace t e.id (e.base + e.c*e.b) e.b) ∧
    (e.op = 3 ∨ e.op = 4 → Permit trace t e.id e.base 16 ∧ e.base % 8 = 0) ∧
    (e.op = 4 → ∀ k, k < (BitVec.ofNat 32 e.b).toInt.natAbs →
      Permit trace t e.c (e.d + k*8) 8 ∧ e.c ≠ e.id ∧ e.d % 8 = 0) ∧
    (e.op = 4 → e.a = 0 → e.c = 0 ∧ e.d = 0 ∧ (BitVec.ofNat 32 e.b).toInt.natAbs = 0) :=
  ⟨HeapPrefix.vector checked complete a,HeapPrefix.header checked complete a,
    fun op _ => HeapPrefix.limb checked complete a op,HeapPrefix.sentinel checked complete a⟩

theorem noReturn {r s i j : Nat} (a : At trace wire r i) (b : At trace wire s j) (lt : r < s)
    (op : (observed trace wire r i).op = 1 ∨ (observed trace wire r i).op = 5) (p n : Nat) :
    ¬ Permit trace (tick trace wire s j) (observed trace wire r i).id p n :=
  retirement checked complete a b lt op p n

theorem everyResize {r i : Nat} (a : At trace wire r i) (op : (observed trace wire r i).op = 5) :
    let left := observed trace wire r i
    let right := observed trace wire (r+1) (i+1)
    At trace wire (r+1) (i+1) ∧ right.op = 6 ∧ left.id ≠ right.id ∧
      (∀ p n, ¬ Permit trace (i+1) left.id p n ∧ ¬ Permit trace (i+1) right.id p n) ∧
      Permit trace (i+2) right.id right.base right.size :=
  HeapPrefix.resize checked complete a op

theorem bound : snapshots trace old new = true := by decide +kernel

theorem throughout {i j t : Nat} (hi : i < old.count) (hj : j < new.count)
    (same : (row old i).id = (row new j).id) (ht : t ≤ trace.length) :
    Permit trace t (row old i).id (row old i).base (row old i).size :=
  persistent checked bound hi hj same ht

/-- All 1,888 reservations after the first instruction are already
live at its model exit. They survive through the remaining 95 steps,
including both allocations newly reachable since the boot snapshot. -/
theorem allocated : new.count = 1888 ∧
    all (fun i => decide ((life trace (reference trace true i)).start ≤ model 0)) new.count = true :=
  by decide +kernel

theorem resident {i t : Nat} (hi : i < new.count) (lo : model 0 ≤ t) (up : t ≤ trace.length) :
    Permit trace t (row new i).id (row new i).base (row new i).size := by
  obtain ⟨a,last,eq,base,sz,_⟩ := of_decide_eq_true (every (Bool.and_eq_true_iff.mp bound).2 hi)
  have first := of_decide_eq_true (every allocated.2 hi)
  have live : Active (life trace (reference trace true i)) t :=
    ⟨Nat.le_trans first lo,Nat.lt_of_le_of_lt up last.2⟩
  exact ⟨_,a,live,eq,sz ▸ (proper checked a).2.2.1,Nat.le_of_eq base,by rw [base,sz]; exact Nat.le_refl _⟩

theorem afterSub {r i j : Nat} (a : At trace wire r i) (lo : 3890 ≤ r) (hj : j < new.count) :
    Permit trace (tick trace wire r i) (row new j).id (row new j).base (row new j).size := by
  have first : At trace wire 3890 (model 0) := by unfold At; decide +kernel
  have lower := monotone complete first a lo
  have upper := a.1
  apply resident hj <;> unfold tick <;> split <;> omega

/-- Each borrowed mpz_t header has an opening, a checked use at the
next anchor and a closing. The 28 distinct IDs are in a separate range
from ordinary allocations. The addresses may be reused. -/
def borrows : List (Nat × Nat) :=
  [(2205,2214),(3421,3430),(4455,4461),(4829,4835),(5213,5221),(6638,6644),
   (6834,6840),(7029,7035),(7213,7219),(7589,7595),(7772,7778),(7956,7962),
   (8139,8145),(8537,8543),(8720,8726),(8915,8921),(9103,9109),(9954,9962),
   (20378,20386),(26050,26058),(26438,26446),(26826,26834),(27214,27222),
   (27604,27612),(27992,28000),(28380,28388),(28793,28801),(29435,29444)]

def borrow (k : Nat) := borrows[k]?.getD (0,0)
def borrowed (k : Nat) :=
  let (b,d) := borrow k
  let x := event trace b
  let y := event trace (b+1)
  let z := event trace d
  decide (b+1 < d ∧ d < trace.length ∧ x.op = 0 ∧ y.op = 4 ∧ z.op = 1 ∧
    x.id = 2^32+k ∧ x.id = y.id ∧ y.id = z.id ∧ y.size = 16 ∧
    x.base = y.base ∧ y.base = z.base ∧ (k+1 < 28 → d < (borrow (k+1)).1))

theorem intervals : borrows.length = 28 ∧ all borrowed 28 = true := by decide +kernel

theorem stack {k : Nat} (hk : k < 28) :
    let b := (borrow k).1
    let d := (borrow k).2
    let id := 2^32+k
    Permit trace (b+1) id (event trace b).base 16 ∧
      (∀ t p n, t ≤ b → ¬ Permit trace t id p n) ∧
      (∀ t p n, d < t → ¬ Permit trace t id p n) := by
  obtain ⟨bd,lt,x,y,z,ids,xy,yz,_,base,_,_⟩ := of_decide_eq_true (every intervals.2 hk)
  dsimp only
  have live := (HeapTransient.header checked (Nat.lt_trans bd lt) (.inr y)).1
  rw [← ids]
  refine ⟨?_,fun _ _ _ le => unborn checked (by omega) (.inl x) le,?_⟩
  · rw [xy]
    rw [← base] at live
    exact live
  · rw [xy,yz]
    exact fun _ _ _ later => expired checked lt (.inl z) later

#print axioms schedule
#print axioms coverage
#print axioms spans
#print axioms guards
#print axioms noReturn
#print axioms everyResize
#print axioms bound
#print axioms throughout
#print axioms allocated
#print axioms resident
#print axioms afterSub
#print axioms intervals
#print axioms stack
end NiuePay.HeapPrefixRun
