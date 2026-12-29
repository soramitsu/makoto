import HostCellEntryLeast

/-! Compute the least sufficient fuel from the ordinary execution.
    The control states and all previous host effects determine this
    number, independently of any extra stock the evaluator supplied. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

open HostReserve.VC.Bound (grow extend effectMore threshold)
variable {extra : List Nat} {m : Nat}

theorem exhausted {u : HostBox.Memory obs} {z : Raw.Config Raw.Window}
    (path : Live Raw.machine (engine obs o) p f b k c s z u) (low : n ≤ k) :
    seek p f b o n c s = none := by
  induction path generalizing n with
  | here =>
    obtain rfl : n = 0 := by omega
    rfl
  | @more j c z s u d go _ ih =>
    cases n with
    | zero => rfl
    | succ n =>
      obtain ⟨effect,shape,status,result⟩ := go
      by_cases time : c.ticks < b.steps
      · simp [seek,guard,time,effect,shape,status,result,ih (n := n) (by omega)]
      · simp [seek,guard,time]

theorem sameSearch (ready : Boot p a f c t) (le : n ≤ a.fuel) :
    seek p f a.budget a.oracle n c (HostBox.start a f t) =
      (enter p (refuel a n)).map (supply (additional a f t n a.fuel)) := by
  obtain ⟨depth,fn,start,frame⟩ := ready
  have stock : n ≤ (HostBox.start (refuel a n) f t).stock.length := by
    simp [HostBox.start,HostBox.initial,refuel]
  have eq : HostBox.start a f t =
      grow (HostBox.start (refuel a n) f t) (additional a f t n a.fuel) := stocked le
  rw [eq]
  have here : enter p (refuel a n) =
      seek p f a.budget a.oracle n c (HostBox.start (refuel a n) f t) := by
    simp [enter,refuel,depth,fn,start,frame,guard]
  rw [here]
  exact (search stock (Nat.le_refl _)).resolve_right (fun h => Nat.lt_irrefl _ h.1)

theorem exactFuel (start : Opening p a q f c t) (lt : k < a.fuel)
    (path : Live Raw.machine (engine obs a.oracle) p f a.budget k c (HostBox.start a f t) q.ctrl q.data) :
    (arrivesAt p a n ↔ k < n) ∧
    (n ≤ k → ∃ i ticks, HostReserve.enter p (refuel a n) = .rejected .limit i ticks) := by
  have ready : Boot p a f c t := ⟨start.depth,start.function,start.initial,start.prepared⟩
  have miss (low : n ≤ k) : enter p (refuel a n) = none := by
    have err := exhausted path low
    rw [sameSearch ready (by omega)] at err
    exact Option.map_eq_none_iff.mp err
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨z,hit⟩
    exact Nat.lt_of_not_ge (fun low => by rw [miss low] at hit; contradiction)
  · intro high
    rcases Nat.le_total n a.fuel with short | long
    · have yes := (replay start.arrived.1 high path).2.1
      rw [sameSearch ready short] at yes
      obtain ⟨r,enterOk,_⟩ := Option.map_eq_some_iff.mp yes
      exact ⟨r,enterOk⟩
    · exact ⟨_,(growEntry (a := a) (n := a.fuel) start).2 n long⟩
  · intro low
    rcases compared ready (show n ≤ a.fuel by omega) with same|⟨_,_,limit⟩
    · have yes : enter p (refuel a a.fuel) = some q := open_iff.mpr ⟨_,_,_,start⟩
      rw [same,miss low] at yes
      contradiction
    · exact limit

#print axioms exhausted
#print axioms sameSearch
#print axioms exactFuel

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
