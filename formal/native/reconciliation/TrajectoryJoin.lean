import TrajectorySegment
import TrajectoryRows

/-! A call reads exactly the same table used by the source proof.
Neither the order of the windows nor the incoming machine state is a
hypothesis of the final theorem. -/
namespace NiuePay.Trajectory
open BlockedTotals (Totals)
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 65536

structure Checked (a : Segment) (t : Totals) : Prop extends Certificate a where
  input : ∀ img, Contains img a → Input img a.lo a.hi t

theorem checkedLeaf {w : Window} {s t : Frame} {v : Totals}
    (ok : Computed (batch w) s t) (bound : w.first+w.rows ≤ 1000000)
    (rowsOK : inspect w v = true) : Checked (leaf w s t) v :=
  ⟨batchLeaf ok bound, fun _ present => sliceRows ⟨bound,present⟩ rowsOK⟩

theorem combine {a b : Segment} {u v : Totals} (x : Checked a u) (y : Checked b v)
    (adj : a.hi = b.lo) (agree : a.final = b.initial) :
    Checked (merge a b) (plus u v) := by
  refine ⟨glue x.toCertificate y.toCertificate adj agree,?_⟩
  intro img present
  have left := x.ordered
  have right := y.ordered
  have first := x.input img (by
    intro i lo hi
    exact (present i lo (by change i < b.hi; omega)).trans (if_pos hi))
  have last := y.input img (by
    intro i lo hi
    exact (present i (by change a.lo ≤ i; omega) hi).trans (if_neg (by omega : ¬i < a.hi)))
  rw [adj] at first
  exact joinRows first last

theorem callChecked {a : Segment} {w : Window} {bits : Nat} {s t : Frame} {u v : Totals}
    (main : Checked a u) (enter : Computed (setup (reader w)) s a.initial)
    (leave : Computed (suffix w bits) a.final t) (adj : a.hi = w.first)
    (direct : eval setupCode (reader w) s = setup (reader w) s)
    (ready : eval prepareCode (reader w) a.final = prepare (reader w) a.final)
    (bound : w.first+w.rows ≤ 1000000) (rowsOK : inspect w v = true) :
    Checked (surround a w bits s t) (plus u v) := by
  refine ⟨complete main.toCertificate enter leave adj direct ready bound,?_⟩
  intro img present
  have h := main.ordered
  have whole := main.input img (by
    intro i lo hi
    exact (present i lo (by change i < w.first+w.rows; omega)).trans (if_pos hi))
  have cover : Covers img w := by
    refine ⟨bound,?_⟩
    intro i lo hi
    exact (present i (by change a.lo ≤ i; omega) hi).trans (if_neg (by omega : ¬i < a.hi))
  rw [adj] at whole
  exact joinRows whole (sliceRows cover rowsOK)

#print axioms checkedLeaf
#print axioms combine
#print axioms callChecked
end NiuePay.Trajectory
