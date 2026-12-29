import HostCellEntryRecap

/-! Two sharp thresholds follow from any successful constructor
    search. Insufficient fuel or an insufficient program budget each
    force an ordinary limit, including when both are insufficient. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

variable {u : Raw.Budget} {z : Raw.Config Raw.Window} {v : HostBox.Memory obs}
    {m : Nat}

variable {r : Node obs}

theorem sameControl (h : Opening p a q f c t)
    (ok : enter p (refuel a n) = some r) : r.ctrl = q.ctrl := by
  have ready : Boot p a f c t := ⟨h.depth,h.function,h.initial,h.prepared⟩
  have hit : enter p (refuel a a.fuel) = some q := open_iff.mpr ⟨_,_,_,h⟩
  rcases Nat.le_total a.fuel n with le|le
  · rcases compared ready le with same|⟨_,miss,_⟩
    · rw [same,hit] at ok
      cases ok
      rfl
    · rw [hit] at miss
      contradiction
  · rcases compared ready le with same|⟨_,miss,_⟩
    · rw [same,ok] at hit
      cases hit
      rfl
    · rw [ok] at miss
      contradiction

def Enough (p : Schema.Program) (a : HostBox.Request obs) (q : Node obs) :=
  ∃ r, enter p a = some r ∧ r.ctrl = q.ctrl

theorem sufficient (h : Opening p a q f c t) (lt : k < a.fuel)
    (path : Live Raw.machine (engine obs a.oracle) p f a.budget k c (HostBox.start a f t)
      q.ctrl q.data) (room : q.ctrl.ticks < m) (n : Nat) :
    if k < n then Enough p (refuel (recap a m) n) q else Limited p (refuel (recap a m) n) := by
  have changed := recapped h room
  have next : Live Raw.machine (engine obs a.oracle) p f (recap a m).budget k c
      (HostBox.start (recap a m) f t) q.ctrl q.data :=
    samePrefix path h.arrived.1.time room rfl
  have check := exactFuel (n := n) changed lt next
  split
  · rename_i enough
    obtain ⟨r,ok⟩ := check.1.mpr enough
    exact ⟨r,ok,sameControl changed ok⟩
  · rename_i low
    obtain ⟨_,_,err⟩ := check.2 (by omega)
    exact limitOnly err

theorem thresholds (h : Opening p a q f c t) (lt : k < a.fuel)
    (path : Live Raw.machine (engine obs a.oracle) p f a.budget k c (HostBox.start a f t)
      q.ctrl q.data) (n m : Nat) :
    let u := refuel (recap a m) n
    if k < n ∧ q.ctrl.ticks < m then Enough p u q else Limited p u := by
  by_cases room : q.ctrl.ticks < m
  · simpa only [room,and_true] using sufficient h lt path room n
  simp only [room,and_false,ite_false]
  have base := exactFuel (n := n) h lt path
  by_cases enough : k < n
  · obtain ⟨r,ok⟩ := base.1.mpr enough
    obtain ⟨_,_,_,arrive⟩ := open_iff.mp ok
    have late : m ≤ r.ctrl.ticks := by rw [sameControl h ok]; omega
    exact lateClock arrive late
  · obtain ⟨_,_,err⟩ := base.2 (by omega)
    have ready : Boot p (refuel a n) f c t := ⟨h.depth,h.function,h.initial,h.prepared⟩
    have bound : m ≤ (refuel a n).budget.steps :=
      Nat.le_trans (Nat.le_of_not_gt room) (Nat.le_of_lt h.arrived.1.time)
    exact lower ready bound (limitOnly err)

#print axioms sameControl
#print axioms sufficient
#print axioms thresholds

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
