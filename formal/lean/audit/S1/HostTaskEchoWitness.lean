import HostTaskEchoRetry

/-! Keep the original action distinct from the reason for a cut.
    Erasing these annotations recovers precisely the same scheduler
    transition, including the original fault. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Raw
open Mutex (Start Table)
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {f : Func} {b big : Raw.Budget} {a : Advice}
    {s z : Raw.Config Window} {i n : Nat} {q u w : Start} {m : Driver emptyObs}
    {o : Heap.Oracle} {ops : List Nat} {j : Mutex.Accept.Post.Task}
open HostReserve.VC.Package.Echo.Parent (root)
open Mutex.Accept.Continuous (eng aligned)
open Mutex.Accept.WorkerTurn (Mem)
variable {mem out : Mem} {fuel site tick : Nat}


inductive Observation where
  | action (original : Mutex.Act)
  | parent
  | worker (stop : Raw.Config Window) (mem : Mem)

def observe (p : Schema.Program) (o : Heap.Oracle) (b : Raw.Budget) (q : Start) : Observation :=
  match Relay.Entry.Socket.action p o b q with
  | .fault .limit =>
    if q.ctrl.ticks = root.budget.steps then .parent else .action (.fault .limit)
  | .fault .invalid =>
    match diagnose p b q with
    | some (z,m) => .worker z m
    | none => .action (.fault .invalid)
  | act => .action act

def Observation.erase : Observation → Mutex.Act
  | .action act => act
  | .parent => .fault .limit
  | .worker .. => .fault .invalid

theorem originalAction :
    (observe p o b q).erase = (Relay.Entry.Socket.system p o b).dispatch q := by
  change (observe p o b q).erase = Relay.Entry.Socket.action p o b q
  unfold observe
  split
  next hit => split <;> exact hit.symm
  next hit => split <;> exact hit.symm
  rfl

theorem workerObserved :
    observe p o b q = .worker z out ↔ WorkerStop p b q z out := by
  constructor
  · intro ok
    unfold observe at ok
    split at ok
    · split at ok <;> contradiction
    · split at ok <;> try contradiction
      next found => cases ok; exact workerIff.mp found
    contradiction
  · intro checked
    rw [observe,checked.original o,workerIff.mpr checked]

theorem parentObserved :
    observe p o b q = .parent ↔ q.aux 1 = none ∧ spent Raw.machine root.budget q.ctrl = true ∧
      q.ctrl.ticks = root.budget.steps := by
  constructor
  · intro ok
    unfold observe at ok
    split at ok
    next hit =>
      split at ok <;> try contradiction
      exact ⟨(parentLimit.mp hit).1,(parentLimit.mp hit).2,by assumption⟩
    · split at ok <;> contradiction
    contradiction
  · rintro ⟨held,spentAt,time⟩
    rw [observe,parentLimit.mpr ⟨held,spentAt⟩]
    simp [time]

theorem unclassified :
    observe p o b q = .action (.fault .invalid) ↔
    Relay.Entry.Socket.action p o b q = .fault .invalid ∧ diagnose p b q = none := by
  constructor
  · intro ok
    have raw := (originalAction (p := p) (o := o) (b := b) (q := q)).symm
    rw [ok] at raw
    have fail : Relay.Entry.Socket.action p o b q = .fault .invalid := raw
    refine ⟨fail,?_⟩
    cases check : diagnose p b q with
    | none => rfl
    | some pair =>
      obtain ⟨z,v⟩ := pair
      have worker := workerObserved (o := o) |>.mpr (workerIff.mp check)
      rw [ok] at worker
      contradiction
  · rintro ⟨fail,empty⟩
    rw [observe,fail,empty]

theorem observedFault {r : Table} {tag : Tasks.Tag} {why : Raw.Full.Fault}
    (live : r.tasks.read i = some (.live tag q))
    (bad : (observe p o b q).erase = .fault why) :
    Tasks.Step (Relay.Entry.Socket.system p o b) (.running r) (.fault why) := by
  rw [originalAction] at bad
  exact .schedule live (by rw [bad]; exact .fault)

#print axioms originalAction
#print axioms workerObserved
#print axioms parentObserved
#print axioms unclassified
#print axioms observedFault
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
