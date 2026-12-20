import HeapLayout

/-! Allocation lifetime across snapshots. A live ID can persist with
the same owner, reservation and shape, or it can disappear. Any newly
reachable ID must exceed the maximum of all preceding snapshots. The
check is conservative for an old allocation that was once unreachable.
A resize that changes the extent requires a fresh ID even in place. -/
namespace NiuePay.HeapEpoch
open HeapSafety HeapLayout
set_option autoImplicit false
set_option maxHeartbeats 4000000

def Stable (x y : Region) : Prop :=
  x.id = y.id ∧ x.owner = y.owner ∧ x.kind = y.kind ∧ x.base = y.base ∧
  x.size = y.size ∧ x.alignment = y.alignment ∧ x.start = y.start ∧ x.bytes = y.bytes

instance (x y : Region) : Decidable (Stable x y) := by unfold Stable; infer_instance

def existing (old new : Table) (i : Nat) : Bool :=
  let j := aux new i 4
  decide ((row new i).id ≤ old.high → j < old.count ∧ Stable (row old j) (row new i))

def transition (old new : Table) : Bool :=
  decide (old.high ≤ new.high) && all (existing old new) new.count

structure Follows (old new : Table) : Prop where
  high : old.high ≤ new.high
  known : ∀ y ∈ regions new, y.id ≤ old.high → ∃ x ∈ regions old, Stable x y

variable {a b c : Table} {x y z : Region}

theorem checkedTransition (ok : transition a b = true) : Follows a b := by
  obtain ⟨increasing,entries⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true increasing,?_⟩
  intro y mem known
  obtain ⟨i,hi,rfl⟩ := membership.mp mem
  have h := every entries hi
  rw [existing] at h
  have g := (of_decide_eq_true h) known
  exact ⟨_,membership.mpr ⟨_,g.1,rfl⟩,g.2⟩

theorem same (a : Table) : Follows a a :=
  ⟨Nat.le_refl _,fun y h _ => ⟨y,h,by simp [Stable]⟩⟩

theorem transitive (first : Follows a b) (last : Follows b c) : Follows a c := by
  refine ⟨Nat.le_trans first.high last.high,?_⟩
  intro z hz seen
  obtain ⟨y,hy,matchY⟩ := last.known z hz (Nat.le_trans seen first.high)
  obtain ⟨x,hx,matchX⟩ := first.known y hy (matchY.1.symm ▸ seen)
  refine ⟨x,hx,?_⟩
  unfold Stable at *
  omega

theorem survives (ok : accept a = true) (change : Follows a b)
    (hx : x ∈ regions a) (hy : y ∈ regions b) (eq : x.id = y.id) : Stable x y := by
  obtain ⟨z,hz,stable⟩ := change.known y hy (eq ▸ bound ok hx)
  rw [(valid ok).identity _ hx _ hz (eq.trans stable.1.symm)]
  exact stable

theorem resized (ok : accept a = true) (change : Follows a b)
    (hx : x ∈ regions a) (hy : y ∈ regions b) (resize : x.size ≠ y.size ∨ x.base ≠ y.base) :
    x.id ≠ y.id := by
  intro eq
  have h := survives ok change hx hy eq
  unfold Stable at h
  omega

theorem noReturn {id : Nat} (change : Follows a b) (seen : id ≤ a.high)
    (dead : ∀ r ∈ regions a, r.id ≠ id) : ∀ r ∈ regions b, r.id ≠ id := by
  intro r mem eq
  obtain ⟨x,hx,stable⟩ := change.known r mem (eq.symm ▸ seen)
  exact dead _ hx (stable.1.trans eq)

theorem stale (ok : accept a = true) (hx : x ∈ regions a) (first : Follows a b)
    (dead : ∀ r ∈ regions b, r.id ≠ x.id) (later : Follows b c)
    (addr n : Nat) : redeem (regions c) x.owner x.id addr n = none :=
  retired (noReturn later (Nat.le_trans (bound ok hx) first.high) dead)

theorem replacement (ok : accept a = true) (after : accept b = true) (change : Follows a b)
    (hx : x ∈ regions a) (hy : y ∈ regions b) (reuse : x.base = y.base) (new : x.id ≠ y.id) :
    ∀ r ∈ regions b, r.id ≠ x.id := by
  intro z hz eq
  have sameBase := survives ok change hx hz eq.symm
  have ne : z ≠ y := by intro h; subst z; exact new eq.symm
  have apart := (valid after).separate _ hz _ hy ne
  have sz := (valid after).fits _ hz
  have sy := (valid after).fits _ hy
  unfold Apart at apart
  unfold Good at sz sy
  unfold Stable at sameBase
  omega

theorem unchanged (ok : accept a = true) (after : accept b = true)
    (change : Follows a b) {i : Nat} (hi : i < 1391) : row a i = row b i := by
  obtain ⟨ha,ra⟩ := roots ok hi
  obtain ⟨hb,rb⟩ := roots after hi
  have keep := survives ok change ha hb (ra.2.2.1.trans rb.2.2.1.symm)
  obtain ⟨r,s,t,u,v,w,p,q⟩ := keep
  have j := ra.2.2.2.1.trans rb.2.2.2.1.symm
  generalize row a i = left at *
  generalize row b i = right at *
  cases left; cases right
  simp_all only

structure Stamp where
  tick : Nat
  table : Table

/-- A clock entry holds up to, but excludes, the next tick. -/
def current (start : Stamp) : List Stamp → Nat → Table
  | [], _ => start.table
  | s::rest, i => if i < s.tick then start.table else current s rest i

def chain (n : Nat) (start : Stamp) : List Stamp → Bool
  | [] => decide (start.tick < n)
  | s::rest => decide (start.tick < s.tick) && transition start.table s.table &&
      accept s.table && chain n s rest

def timeline (n : Nat) (start : Stamp) (changes : List Stamp) : Bool :=
  decide (start.tick = 0 ∧ n ≤ 2^64) && accept start.table && chain n start changes

variable {s : Stamp} {rest : List Stamp} {n i j : Nat}

theorem epochs (ok : chain n s rest = true) (boot : accept s.table = true) (i : Nat) :
    accept (current s rest i) = true ∧ Follows s.table (current s rest i) := by
  induction rest generalizing s with
  | nil => exact ⟨boot,same _⟩
  | cons t ts ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨prior,next⟩ := Bool.and_eq_true_iff.mp head
    have change := checkedTransition (Bool.and_eq_true_iff.mp prior).2
    rw [current]
    split
    · exact ⟨boot,same _⟩
    · have upcoming := ih tail next
      exact ⟨upcoming.1,transitive change upcoming.2⟩

theorem available (ok : timeline n s rest = true) (_hi : i < n) :
    Valid (regions (current s rest i)) := by
  obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp ok
  exact valid (epochs tail (Bool.and_eq_true_iff.mp first).2 i).1

private theorem order (ok : chain n s rest = true) (boot : accept s.table = true)
    (le : i ≤ j) : Follows (current s rest i) (current s rest j) := by
  induction rest generalizing s with
  | nil => exact same _
  | cons t ts ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨prior,next⟩ := Bool.and_eq_true_iff.mp head
    have change := checkedTransition (Bool.and_eq_true_iff.mp prior).2
    rw [current,current]
    by_cases later : j < t.tick
    · rw [if_pos later,if_pos (by omega)]
      exact same _
    · rw [if_neg later]
      split
      · exact transitive change (epochs tail next j).2
      · exact ih tail next

theorem across (ok : timeline n s rest = true) (le : i ≤ j) (_last : j < n) :
    Follows (current s rest i) (current s rest j) := by
  obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp ok
  exact order tail (Bool.and_eq_true_iff.mp first).2 le

theorem controls :
    let before := [Region.mk 2 3 3 1600 4096 8 8 4096 8]
    let after := [Region.mk 2 3 3 1601 4096 16 8 4096 16]
    redeem before 2 1600 4096 8 = some 4096 ∧
    redeem before 2 1600 4096 9 = none ∧
    redeem before 3 1600 4096 8 = none ∧
    redeem after 2 1600 4096 8 = none ∧
    resolve after 2 4096 8 = some 4096 ∧
    redeem after 2 1601 4096 16 = some 4096 := by decide

#print axioms checkedTransition
#print axioms same
#print axioms transitive
#print axioms survives
#print axioms resized
#print axioms noReturn
#print axioms stale
#print axioms replacement
#print axioms unchanged
#print axioms epochs
#print axioms available
#print axioms across
#print axioms controls
end NiuePay.HeapEpoch
