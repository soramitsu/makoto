import TrajectoryMemory
import RetailResult

/-! Interpret each little-endian slice in the execution image as the
corresponding checked Core rows. Establish the source preconditions and
the seven unbounded aggregate values without executing a native checker. -/
namespace NiuePay.Trajectory
open RetailResult
open BlockedTotals (Totals)
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 65536

def row (w : Window) (i : Nat) : Batch.Row :=
  ⟨BitVec.ofNat 8 (w.kind >>> (8*i)), BitVec.ofNat 64 (w.due >>> (64*i)),
   BitVec.ofNat 64 (w.received >>> (64*i)), BitVec.ofNat 64 (w.waived >>> (64*i)),
   BitVec.ofNat 64 (w.count >>> (64*i)), BitVec.ofNat 64 (w.assessedCount >>> (64*i)),
   BitVec.ofNat 64 (w.assessedFee >>> (64*i)), BitVec.ofNat 8 (w.flags >>> (8*i))⟩

def rows (img : Image) (lo n : Nat) :=
  (List.range' lo n).map fun i => row (img i) (i-(img i).first)

def materialize (w : Window) := (List.range w.rows).map (row w)

instance (r : Batch.Row) : Decidable (scheduledRow r) := by
  unfold scheduledRow
  infer_instance

def sumsEq (a b : Totals) : Bool :=
  a.maintenance == b.maintenance && a.scheduled == b.scheduled &&
  a.received == b.received && a.forgiven == b.forgiven && a.payments == b.payments &&
  a.qualifying == b.qualifying && a.credited == b.credited

theorem sums {a b : Totals} (h : sumsEq a b = true) : a = b := by
  cases a
  cases b
  simp only [sumsEq,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

def inspect (w : Window) (t : Totals) :=
  let rs := materialize w
  rs.all (fun r => decide (scheduledRow r)) && sumsEq (aggregate rs) t

def plus (a b : Totals) : Totals :=
  ⟨a.maintenance+b.maintenance,a.scheduled+b.scheduled,a.received+b.received,
   a.forgiven+b.forgiven,a.payments+b.payments,a.qualifying+b.qualifying,
   a.credited+b.credited⟩

structure Input (img : Image) (lo hi : Nat) (t : Totals) : Prop where
  ordered : lo ≤ hi
  good : ∀ r ∈ rows img lo (hi-lo), r.valid
  exactSums : aggregate (rows img lo (hi-lo)) = t

theorem sliceRows {img : Image} {w : Window} {t : Totals} (c : Covers img w)
    (h : inspect w t = true) : Input img w.first (w.first+w.rows) t := by
  have eq : rows img w.first (w.first+w.rows-w.first) = materialize w := by
    simp only [rows,materialize,Nat.add_sub_cancel_left]
    apply List.ext_getElem
    · simp
    intro i lo hi
    have bound : i < w.rows := by simpa using hi
    simp [c.present (w.first+i) (by omega) (by omega)]
  obtain ⟨ok,total⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨by omega,?_,?_⟩ <;> rw [eq]
  · exact fun r hr => validRow r (of_decide_eq_true (List.all_eq_true.mp ok r hr))
  exact sums total
where
  validRow (r : Batch.Row) (h : scheduledRow r) := RetailResult.valid h

theorem joinRows {img : Image} {a b c : Nat} {u v : Totals}
    (left : Input img a b u) (right : Input img b c v) :
    Input img a c (plus u v) := by
  have l := left.ordered
  have r := right.ordered
  have eq : rows img a (c-a) = rows img a (b-a) ++ rows img b (c-b) := by
    unfold rows
    rw [show c-a = (b-a)+(c-b) by omega,← List.range'_append,List.map_append]
    simp [Nat.add_sub_of_le l]
  refine ⟨by omega,?_,?_⟩ <;> rw [eq]
  · intro x hx
    exact (List.mem_append.mp hx).elim (left.good x) (right.good x)
  rw [← left.exactSums,← right.exactSums]
  simp only [aggregate,plus,List.map_append,List.sum_append]

#print axioms sliceRows
#print axioms joinRows
end NiuePay.Trajectory
