import HostWorkerFlexible
import HostWorkerSelectionBound

/-! A fresh or running worker cannot create another task.
    On any successful execution whose initial roster consists of the
    parent alone, the number of parent turns bounds all worker turns. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {q v : Start} {m : Mutex.Machine}
    {r t u : Table} {i tag j n : Nat}

open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster Log NoForkOrJoin mutation)
variable {xs : Events}

theorem Meter.localTurn (h : Meter p b i n r) (law : ListenerRules p b m)
    (live : r.tasks.read i = some (.live 14 q)) : NoForkOrJoin (m.dispatch q) := by
  rcases h with ⟨_,_,w,read,fresh⟩|⟨_,_,active⟩
  · cases Option.some.inj (read.symm.trans live)
    rcases law.first q fresh with ⟨_,bad⟩|⟨_,step,_⟩
    · rw [bad];trivial
    rw [step];trivial
  rw [law.later q (active q live)]
  unfold Rounds.action
  split
  · unfold dispatch
    split <;> trivial
  · split <;> trivial
  · split <;> trivial
  trivial

structure Single (r : Table) : Prop where
  rows : Roster r
  initial : r.tasks.next = 2

theorem ListenerRules.track (law : ListenerRules p b m) (one : Single r)
    (log : Log m r xs t) : Tracked p b 2 xs t := by
  rw [← one.initial]
  exact law.fromRoster one.rows log

theorem Tracked.unchanged (h : Tracked p b 2 xs r) (law : ListenerRules p b m)
    (ne : i ≠ 1) (live : r.tasks.read i = some (.live tag q))
    (fire : Tasks.Fire m r i tag (m.dispatch q) (.running t)) :
    t.tasks.next = r.tasks.next := by
  obtain ⟨pos,high,_,child⟩ := h.rows.active live
  have paid := h.issuedAt i (by omega) high
  cases child ne
  exact (Constructor.Entry.Dispatch.Rules.Levels.Rounds.workerFrame
    (paid.localTurn law live) fire).1

theorem ListenerRules.freshCount (law : ListenerRules p b m) (one : Single r)
    (log : Log m r xs t) : count 0 xs = 0 ∧ t.tasks.next ≤ 2 + count 1 xs := by
  induction log with
  | start => exact ⟨rfl,Nat.le_of_eq one.initial⟩
  | @record u z j g w ys before active fire ih =>
    have h := law.track one before
    obtain ⟨low,high,_⟩ := h.rows.active active
    rw [counted,counted,if_neg (show 0 ≠ j by omega),Nat.add_zero]
    refine ⟨ih.1,?_⟩
    by_cases main : j = 1
    · rw [if_pos main.symm]
      have step := mutation (law.birth w).2 high fire
      rcases step.next with ⟨same,_⟩|⟨inc,_⟩ <;> omega
    rw [if_neg (Ne.symm main),Nat.add_zero,h.unchanged law main active fire]
    exact ih.2

theorem ListenerRules.total (law : ListenerRules p b m) (one : Single r)
    (log : Log m r xs t) :
    xs.length ≤ count 1 xs + (t.tasks.next - 2)*b.steps := by
  have tracked := law.track one log
  have low := tracked.rows.cursor
  have sum := countLimit (t.tasks.next-2) b.steps (xs.map Prod.fst)
    (law.freshCount one log).1 (fun i bound => tracked.future i (by omega))
    (fun i pos bound => (tracked.issuedAt i pos (by omega)).limit)
  rw [List.length_map] at sum
  exact sum

theorem ListenerRules.turns (law : ListenerRules p b m) (one : Single r)
    (log : Log m r xs t) : xs.length ≤ count 1 xs * (b.steps + 1) := by
  have size := (law.freshCount one log).2
  have bound := Nat.mul_le_mul_right b.steps (show t.tasks.next - 2 ≤ count 1 xs by omega)
  rw [Nat.mul_succ]
  have time := law.total one log
  omega

#print axioms Meter.localTurn
#print axioms ListenerRules.track
#print axioms Tracked.unchanged
#print axioms ListenerRules.freshCount
#print axioms ListenerRules.total
#print axioms ListenerRules.turns

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
