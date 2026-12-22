import TrajectoryCode

/-! Join leaves only when the row boundaries and the complete architectural
states agree. Restriction to the declared row range lets us assemble all
eight arrays before starting execution. -/
namespace NiuePay.Trajectory
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 32768

structure Segment where
  lo : Nat
  hi : Nat
  duration : Nat
  table : Image
  initial : Frame
  final : Frame

def Contains (image : Image) (a : Segment) :=
  ∀ i, a.lo ≤ i → i < a.hi → image i = a.table i

structure Certificate (a : Segment) : Prop where
  ordered : a.lo ≤ a.hi
  run : ∀ img, Contains img a → Runs imageCode img a.duration a.initial a.final

def leaf (w : Window) (s t : Frame) : Segment :=
  ⟨w.first,w.first+w.rows,5121,fun _ => w,s,t⟩

theorem batchLeaf {w : Window} {s t : Frame} (ok : Computed (batch w) s t)
    (bound : w.first+w.rows ≤ 1000000) : Certificate (leaf w s t) := by
  refine ⟨Nat.le_add_right _ _,?_⟩
  intro img present
  exact runComputed batchVerified (w := w) ⟨bound,present⟩ ok

def merge (a b : Segment) : Segment :=
  ⟨a.lo,b.hi,a.duration+b.duration,fun i => if i < a.hi then a.table i else b.table i,
    a.initial,b.final⟩

theorem glue {a b : Segment} (u : Certificate a) (v : Certificate b)
    (adj : a.hi = b.lo) (agree : a.final = b.initial) : Certificate (merge a b) := by
  have left := u.ordered
  have right := v.ordered
  refine ⟨show a.lo ≤ b.hi by omega,?_⟩
  intro img present
  have first := u.run img (by
    intro i lo hi
    exact (present i lo (by change i < b.hi; omega)).trans (if_pos hi))
  have last := v.run img (by
    intro i lo hi
    exact (present i (by change a.lo ≤ i; omega) hi).trans (if_neg (by omega : ¬i < a.hi)))
  rw [agree] at first
  exact first.join last

def surround (a : Segment) (w : Window) (bits : Nat) (s t : Frame) : Segment :=
  ⟨a.lo,w.first+w.rows,67+a.duration+(140+(cost w.rows bits+67)),
    fun i => if i < a.hi then a.table i else w,s,t⟩

theorem complete {a : Segment} {w : Window} {bits : Nat} {s t : Frame}
    (main : Certificate a) (enter : Computed (setup (reader w)) s a.initial)
    (leave : Computed (suffix w bits) a.final t) (adj : a.hi = w.first)
    (direct : eval setupCode (reader w) s = setup (reader w) s)
    (ready : eval prepareCode (reader w) a.final = prepare (reader w) a.final)
    (bound : w.first+w.rows ≤ 1000000) :
    Certificate (surround a w bits s t) := by
  have h := main.ordered
  refine ⟨show a.lo ≤ w.first+w.rows by omega,?_⟩
  intro img present
  have whole := main.run img (by
    intro i lo hi
    exact (present i lo (by change i < w.first+w.rows; omega)).trans (if_pos hi))
  have cover : Covers img w := by
    refine ⟨bound,?_⟩
    intro i lo hi
    exact (present i (by change a.lo ≤ i; omega) hi).trans (if_neg (by omega : ¬i < a.hi))
  have before : Runs imageCode img 67 s a.initial :=
    runComputed setupVerified cover ⟨direct.trans enter.equal,enter.good⟩
  refine (before.join whole).join (runComputed (suffixVerified w.rows bits) cover ⟨?_,leave.good⟩)
  rw [ready]
  exact leave.equal

#print axioms batchLeaf
#print axioms glue
#print axioms complete
end NiuePay.Trajectory
