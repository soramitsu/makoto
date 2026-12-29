import HostCellRaceBound

/-! Eliminate the auxiliary task-id stream from the time bound.
    Reachable maximal results are exactly the allocation verdict. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Race
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Choices Decision
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

open Nested.After.Minimum

variable {m : Mutex.Machine} {r : Table} {n k : Nat} {dest : State} {path : Nat → State}
    {bs : List UInt8} {p : Schema.Program} {s : Chain}

theorem steps (h : Bound m r n dest) (start : path 0 = .running r)
    (moves : ∀ j, j < k → Tasks.Step m (path j) (path (j+1))) : k ≤ n := by
  have choose (j : Nat) : ∃ i, j < k → Decision.At m (path j) i (path (j+1)) := by
    by_cases lt : j < k
    · have pick {x y : State} (step : Tasks.Step m x y) : ∃ i, Decision.At m x i y := by
        cases step with
        | schedule slot fire => exact ⟨_,_,rfl,_,_,slot,fire⟩
      obtain ⟨i,fired⟩ := pick (moves j lt)
      exact ⟨i,fun _ => fired⟩
    · exact ⟨0,fun yes => (lt yes).elim⟩
  exact h.1 path (fun j => Classical.choose (choose j)) k start (fun j => Classical.choose_spec (choose j))

theorem unique (h : Bound m r n dest) (y : State) :
    Tasks.Reachable m (.running r) y ∧ Stopped m y ↔ y = dest := by
  constructor
  · rintro ⟨ran,last⟩
    exact (h.2 y ran).2.mp last
  · rintro rfl
    have ran := (h.2 _ .refl).1
    exact ⟨ran,(h.2 _ ran).2.mpr rfl⟩

theorem complete (inspected : Decision.inspect bs = some (p,s)) (ok : Prefix.verified p = true) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧
    ∀ tape o, let m := system p tape o
      let start := Tasks.State.running s.firstPool
      (∀ y, Tasks.Reachable m start y ∧ Stopped m y ↔ y = Decision.verdict o) ∧
      (∀ y, Tasks.Reachable m start y → Tasks.Reachable m y (Decision.verdict o)) ∧
      ∀ (x : Nat → State), x 0 = start →
        (∀ k, (∀ j, j < k → Tasks.Step m (x j) (x (j+1))) → k ≤ turns o) ∧
        ¬ ∀ j, Tasks.Step m (x j) (x (j+1)) := by
  obtain ⟨same,all⟩ := fromBytes inspected ok
  refine ⟨same,?_⟩
  intro tape o m start
  have h := all tape o
  refine ⟨unique h,fun y path => (h.2 y path).1,?_⟩
  intro x beg
  refine ⟨fun _ moves => steps h beg moves,?_⟩
  intro forever
  have impossible := steps (k := turns o + 1) h beg (fun j _ => forever j)
  omega

#print axioms unique
#print axioms complete

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Race
