import HostTaskCost
import SharedHeapReachable

/-! Count external shared references alongside suspended host and heap
    calls. The caller retains these references until its continuation
    runs. The external reference table and the private allocation
    inventory are separate. This view compares no addresses between them. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Owners
open Raw.Full.SharedHeap Raw.Full.SharedHeap.Schedule
open HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

variable {Q V : Type} [DecidableEq V] {p : Schema.Program} {obs : Obs}
  {D : Driver Q V obs} {S : Spec Q V} {view : Raw.Full.SharedHeap.Schedule.View Q V}
  {q : Q} {root tag i : Nat} {a : Tasks.Pool (Frame Q) V} {s : Raw.Full.SharedHeap.State}

def lift (v : Raw.Full.SharedHeap.Schedule.View Q V) : Raw.Full.SharedHeap.Schedule.View (Frame Q) V where
  stack
    | .task q | .active q .. | .delivered q _ => v.stack q
    | .failed _ => []
  result := v.result

/- An issued operation sees cells, the fresh index and completed
   workers. A suspended call is neither an available driver frame
   nor a completed worker. Keep it in the count in lift above. -/
def project : Option (Tasks.Thread (Frame Q) V) → Option (Tasks.Thread Q V)
  | some (.done t x) => some (.done t x)
  | some (.live t (.task q)) => some (.live t q)
  | _ => none

def driverPool (a : Tasks.Pool (Frame Q) V) : Tasks.Pool Q V :=
  ⟨⟨a.tasks.next,fun i => project (a.tasks.read i)⟩,a.cells⟩

omit [DecidableEq V] in
theorem projected (valid : a.Valid (spec p D S) root) :
    (driverPool a).Valid S.toSpec root := by
  refine ⟨⟨valid.tasks.1,?_⟩,valid.cells⟩
  intro j t read
  change project (a.tasks.read j) = some t at read
  unfold project at read
  split at read <;> try contradiction
  all_goals
    rename_i hit
    cases read
    exact valid.tasks.2 _ _ hit

omit [DecidableEq V] in
theorem completed {v : V} :
    (driverPool a).tasks.read i = some (.done tag v) ↔ a.tasks.read i = some (.done tag v) := by
  change project (a.tasks.read i) = _ ↔ _
  unfold project
  split <;> simp_all

/-- Ordinary scheduler actions are checked using the driver's own
    frames. At delivery, the reference balance can depend on the
    actual answer. No heap trace for interpreter steps is required. -/
structure Obligations (view : Raw.Full.SharedHeap.Schedule.View Q V) (D : Driver Q V obs) (S : Spec Q V) (root : Nat) : Prop where
  issue : ∀ tag q act, S.frame tag q → D.issue q = .schedule act →
    ∀ (r : Tasks.Pool Q V) s i, r.Valid S.toSpec root → Good s →
    r.tasks.read i = some (.live tag q) → localGoals view (normal D) r s i q act
  resume : ∀ tag q ans, allowed D S tag q ans → ∀ s, Good s →
    ∃ t, Balance s t (view.stack q) (view.stack (D.resume q ans))

theorem ordinary {act : Tasks.Action Q V Raw.Full.Fault}
    (control : localGoals view (normal D) (driverPool a) s i q act) :
    localGoals (lift view) (machine p D) a s i (.task q) (suspend act) := by
  cases act <;> try exact control
  case join j tag k =>
    exact fun x ready => control x (completed.mpr ready)
  case atomic _ _ op => cases op <;> exact control

omit [DecidableEq V] in
private theorem starting {arg : Input} (v : Raw.Full.SharedHeap.Schedule.View Q V)
    (valid : holds p D S tag (start p q arg)) :
    (lift v).stack (start p q arg) = v.stack q := by
  unfold start at valid ⊢
  split <;> try rfl
  split <;> first | rfl | (simp_all [holds])

omit [DecidableEq V] in
private theorem stepping {f : Schema.Func} {b : Raw.Budget} {n : Nat} {c : Control}
    {d : Raw.Full.X Change} (v : Raw.Full.SharedHeap.Schedule.View Q V)
    (valid : holds p D S tag (update p q f b n c d)) :
    (lift v).stack (update p q f b n c d) = v.stack q := by
  cases d <;> simp only [update] at valid ⊢ <;>
    (repeat' split) <;> first | rfl | (simp_all [holds])

theorem transfers (ok : rules p D S) (balance : Obligations view D S root) :
    discipline (lift view) (machine p D) (spec p D S) root := by
  intro a s i tag t valid aligned hit
  have inv : holds p D S tag t := (valid.tasks.2 _ _ hit).2.2
  have next := (validStep ok t inv).1
  have good := aligned.good
  change localGoals _ _ _ _ _ _ (dispatch p D t)
  cases t with
  | failed => contradiction
  | delivered q ans => exact balance.resume tag q ans inv s good
  | task q =>
    rw [dispatch] at next ⊢
    cases issue : D.issue q with
    | schedule act =>
      apply ordinary
      apply balance.issue tag q act inv issue _ s i (projected valid) good
      change project (a.tasks.read i) = _
      rw [hit]; rfl
    | call arg =>
      rw [issue] at next
      change ∃ t, Balance s t (view.stack q) ((lift view).stack (start p q arg))
      rw [starting (arg := arg) (q := q) (tag := tag) (S := S) (D := D) view next]
      exact ⟨_,Balance.refl good _⟩
  | active q f b fuel c mem =>
    cases fuel with
    | zero => exact ⟨_,Balance.refl good _⟩
    | succ n =>
      rw [dispatch] at next ⊢
      split
      · exact ⟨_,Balance.refl good _⟩
      · rename_i more
        rw [if_neg more] at next
        intro x permit
        have legal := next x permit
        refine ⟨s,?_⟩
        rw [stepping (q := q) (tag := tag) (S := S) (D := D) view legal]
        exact Balance.refl good _

theorem checked (ok : rules p D S) (balance : Obligations view D S root)
    (entry : S.frame root q) (empty : Tasks.Rights.Empty S.permits q)
    (good : Good s) (refs : s.refs.Perm (view.stack q)) :
    Checked (lift view) (machine p D) (spec p D S) (rights S.permits) root (.task q) s := by
  obtain ⟨goals,handles,replies⟩ := derived ok
  refine ⟨goals,entry,transfers ok balance,⟨good,?_⟩,handles,replies,empty⟩
  intro id
  rw [refs.count_eq,startPool]
  dsimp only
  rw [Raw.Full.SharedHeap.Schedule.push]
  change (view.stack q).count id = 0 + (view.stack q).count id
  exact (Nat.zero_add _).symm

theorem schedules (ok : rules p D S) (balance : Obligations view D S root)
    (entry : S.frame root q) (empty : Tasks.Rights.Empty S.permits q)
    (good : Good s) (refs : s.refs.Perm (view.stack q)) :
    (∃ xs, Tasks.Selection.Allowed (machine p D) (startPool root (.task q)) xs ∧
      Tasks.Selection.replay (machine p D) (startPool root (.task q)) xs = some a) ↔
      ∃ t, Trace (machine p D) (lift view) (startPool root (.task q)) s a t := by
  have accepted := checked ok balance entry empty good refs
  exact replay_iff accepted.transfers accepted.goals accepted.entry accepted.init

theorem finishes {w : Price Q} (ok : rules p D S) (balance : Obligations view D S root)
    (entry : S.frame root q) (empty : Tasks.Rights.Empty S.permits q)
    (good : Good s) (refs : s.refs.Perm (view.stack q)) (cost : paid D S w) :
    Tasks.Bound.finishes (machine p D) (S.result root) (w.task q)
      (Tasks.initial root (.task q)) :=
  (checked ok balance entry empty good refs).bounded (localBound cost)

#print axioms transfers
#print axioms checked
#print axioms schedules
#print axioms finishes
end Makoto.S1.HostReserve.VC.Scheduled.Owners
