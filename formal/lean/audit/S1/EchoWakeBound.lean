import EchoWakeProgress
import TaskBudget

/-! Count remaining worker actions, then the parent's distance to
    return or the next signal. A posted permit can increase the latter
    by at most seven. Every post spends a worker action. -/

namespace Makoto.S1.EchoWake
open Schema Tasks Raw.Full EchoCounter
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {d : Context} {s r : Scene} {z : Stage} {u : ServicePool}
  {f : Site → Stmt} {i tag : Nat} {q : Frame}

def workerTime : Frame → Nat
  | .serve => 3
  | .notify => 2
  | .done => 1
  | _ => 0

def ticks : Stage → Nat
  | .woken true => 7
  | .load true => 6
  | .test _ true => 5
  | .park true | .woken false => 4
  | .load false => 3
  | .test _ false => 2
  | .park false => 1
  | .waiting | .stop _ => 0

def remaining (u : ServicePool) := Bound.total workerTime u.tasks u.tasks.next

def budget (s : Scene) := 8 * remaining s.pool + ticks s.stage

theorem maxTicks (z : Stage) : ticks z ≤ 7 := by
  cases z <;> simp [ticks] <;> split <;> decide

theorem zero (n : Nat) (z : Stage) : workerTime (localFrame n z) = 0 := by
  cases z <;> rfl

theorem timeAtMain (ok : Valid d f) (active : Active d ⟨u,z⟩) (y : Stage) :
    remaining (parent d u y) = remaining u := by
  have live : u.tasks.read mainId = some (.live d.tag (localFrame d.limit z)) := active.2
  have bound : mainId < u.tasks.next := (numbered ok active live).1
  have eq := Bound.inside (h := u.tasks) (pay := workerTime)
    (x := some (.live d.tag (localFrame d.limit y))) bound
  rw [live] at eq
  simpa [Bound.value,zero,remaining,parent,Pool.resume,Table.put] using eq

theorem spendsWorker (ok : Valid d f) (active : Active d s) (ne : i ≠ mainId)
    (live : s.pool.tasks.read i = some (.live tag q)) {v : ServicePool}
    (fire : Fire d.machine s.pool i tag (d.machine.dispatch q) (.running v)) :
    remaining v < remaining s.pool := by
  obtain ⟨lt,role⟩ := numbered ok active live
  have cost : 0 < workerTime q ∧ Bound.spends d.machine workerTime q (d.machine.dispatch q) := by
    cases q with
    | serve => exact ⟨by decide,fun _ => by exact Nat.lt_succ_self 2⟩
    | notify => exact ⟨by decide,fun _ _ => by exact Nat.lt_succ_self 1⟩
    | done => exact ⟨by decide,trivial⟩
    | _ => exact False.elim (ne role)
  exact Bound.fire live lt cost.1 cost.2 fire

theorem smaller {v : ServicePool} {z y : Stage} (less : remaining v < remaining u) :
    budget ⟨v,y⟩ < budget ⟨u,z⟩ := by
  have := maxTicks y
  simp only [budget]
  omega

theorem decreases (ok : Valid d f) (active : Active d s) (step : Move d s r) :
    budget r < budget s := by
  cases step with
  | @load u b x found =>
    have eq : remaining (loaded d u x) = remaining u := timeAtMain ok active (.test (word x) b)
    simp only [budget,eq]
    cases b <;> simp [ticks]
  | @test u v b =>
    simp only [budget,timeAtMain ok active]
    cases b <;> simp only [decideAt] <;> split <;> simp [ticks]
  | consume => simp [budget,timeAtMain ok active,ticks]
  | block => simp [budget,ticks]
  | @wake u b => cases b <;> simp [budget,timeAtMain ok active,ticks]
  | serve ne live found =>
    exact smaller (spendsWorker ok active ne live ((transition (a := .service)
      (k := fun _ _ => .notify) (m := d.machine) rfl found).mpr rfl))
  | signal ne live => exact smaller (spendsWorker ok active ne live (.host (x := unit) trivial))
  | finish ne live => exact smaller (spendsWorker ok active ne live (.finish ne))

#print axioms decreases
end Makoto.S1.EchoWake
