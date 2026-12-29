import HostTaskClockOffer
import HostTaskClockGrant

/-! A selected spawn has paid for the continuation on denial and
    every possible issued task id. Its copy, argument and call path
    also replays at the actual parent budget at the same call depth. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {q : Mutex.Start} {d : Request}
    {rest : Mutex.Machine} {why : Raw.Full.Fault} {drivers : Drivers}

open Mutex.Accept
variable {a : HostBox.Request emptyObs} {worker b budget : Raw.Budget}
    {act : Mutex.Act} {child u : Mutex.Start} {tag n : Nat}
    {k : Option Tasks.TaskId → Mutex.Start} {kind : Tasks.Kind} {ops : List EchoShared.Op}

theorem boundSpawn (ok : (bound b q n act).action = .spawn tag child k) :
    spent Raw.machine b q.ctrl = false ∧ n ≤ b.steps ∧ act = .spawn tag child k := by
  unfold bound at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  exact ⟨Bool.eq_false_iff.mpr (by assumption),by omega,ok⟩

theorem noOptionSpawn (ok : (option p b q kind).action = .spawn tag child k) : False := by
  unfold option at ok
  split at ok
  · have eq := (boundSpawn ok).2.2
    unfold finish at eq
    split at eq <;> contradiction
  obtain ⟨_,bad⟩ := diagnostic p b q kind
  rw [bad] at ok
  contradiction

theorem ordinarySpawn (ok : (ordinary b q act).action = .spawn tag child k) :
    spent Raw.machine b q.ctrl = false ∧ (k none).ctrl.ticks ≤ b.steps ∧
      act = .spawn tag child k := by
  cases act with
  | spawn =>
    simp only [ordinary] at ok
    obtain ⟨room,paid,eq⟩ := boundSpawn ok
    cases eq
    exact ⟨room,paid,rfl⟩
  | fault => cases ok
  | next =>
    simp only [ordinary] at ok
    obtain ⟨_,_,eq⟩ := boundSpawn ok
    contradiction
  | _ =>
    simp only [ordinary] at ok
    split at ok <;> cases ok

theorem guardedSpawn (made : Offered p b q act)
    (ok : (classify p b q act).action = .spawn tag child k) :
    spent Raw.machine b q.ctrl = false ∧ (k none).ctrl.ticks ≤ b.steps ∧
      act = .spawn tag child k := by
  unfold classify at ok
  split at ok
  · rename_i no
    change act = .spawn tag child k at ok
    rw [ok] at made
    simp [made.1] at no
  split at ok
  · cases ok
  split at ok
  · exact False.elim (noOptionSpawn ok)
  split at ok
  · exact False.elim (noOptionSpawn ok)
  exact ordinarySpawn ok

theorem selectedSpawn (ok : (checkedMachine p a worker).dispatch q = .spawn tag child k) :
    spent Raw.machine a.budget q.ctrl = false ∧ tag = 14 ∧ Rounds.Born p q child ∧
    (∀ reply, (k reply).ctrl.ticks = q.ctrl.ticks+5 ∧ (k reply).ctrl.ticks ≤ a.budget.steps) ∧
    ∃ z, k = Mutex.Accept.back z ∧
      (Visits p root.budget q EchoShared.launch z ∨ Visits p a.budget q EchoShared.launch z) := by
  simp only [checkedMachine,machine,driver,fallback] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  have issue := tailOffer (p := p) (a := a) (worker := worker) (q := q)
  obtain ⟨room,paid,eq⟩ := guardedSpawn issue ok
  rw [eq] at issue
  obtain ⟨_,target,born,z,rfl,cost,path⟩ := issue
  exact ⟨room,target,born,fun _ => ⟨cost,paid⟩,z,rfl,path⟩

theorem orders (visits : Visits p b q ops u) : q.ctrl.ticks ≤ u.ctrl.ticks := by
  induction visits with
  | nil => exact Nat.le_refl _
  | cons _ _ _ _ _ _ ih => exact Nat.le_trans (Sequence.later _) ih

theorem paidVisits (visits : Visits p b q ops u)
    (depth : budget.depth = b.depth) (paid : u.ctrl.ticks ≤ budget.steps) :
    Visits p budget q ops u := by
  induction visits with
  | nil => exact .nil _
  | cons stack hit code _ go more ih =>
    obtain ⟨room,same⟩ := paidEvent go depth (Nat.le_trans (orders more) paid)
    exact .cons stack hit code room (by rw [same];exact go) (by rw [same];exact ih paid)

theorem replaySpawn (ok : (checkedMachine p a worker).dispatch q = .spawn tag child k)
    (depth : a.budget.depth = root.budget.depth) :
    ∃ z, k = Mutex.Accept.back z ∧ Visits p a.budget q EchoShared.launch z ∧
      z.ctrl.ticks = q.ctrl.ticks+5 ∧ z.ctrl.ticks ≤ a.budget.steps := by
  obtain ⟨_,_,_,paid,z,rfl,path⟩ := selectedSpawn ok
  refine ⟨z,rfl,?_,paid none⟩
  rcases path with earlier|now
  · exact paidVisits earlier depth (paid none).2
  exact now

theorem shortSpawn (made : (Rounds.workerTail p a worker).dispatch q = .spawn tag child k)
    (short : a.budget.steps < q.ctrl.ticks+5) (noMake : make p a.budget q = none)
    (noWrap : wrapper p a.budget q = none) (left : q.aux 9 = none) (right : q.aux 14 = none) :
    (checkedMachine p a worker).dispatch q = .fault .limit := by
  have source := tailOffer (p := p) (a := a) (worker := worker) (q := q)
  rw [made] at source
  obtain ⟨here,_,_,z,back,cost,_⟩ := source
  have over : a.budget.steps < (k none).ctrl.ticks := by
    rw [back]
    exact cost.symm ▸ short
  simp only [checkedMachine,machine,driver,fallback,noMake,noWrap,checkedTail,classify,
    here,bne_self_eq_false,Bool.false_eq_true,ite_false,left,right,Option.isSome_none,made,ordinary]
  split
  · rfl
  unfold bound
  split
  · rfl
  rfl

#print axioms boundSpawn
#print axioms noOptionSpawn
#print axioms ordinarySpawn
#print axioms guardedSpawn
#print axioms selectedSpawn
#print axioms orders
#print axioms paidVisits
#print axioms replaySpawn
#print axioms shortSpawn
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
