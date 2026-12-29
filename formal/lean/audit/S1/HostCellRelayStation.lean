import HostCellRelayJob

/-! A progress invariant for each task. The scheduler tracks cell
    payloads and the registry projection tracks the reference counts.
    Only the parent can perform the option conversion. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table)
open HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open SharedHeap.Schedule
open Nested.After.Minimum
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

open Schedule (book)
open Owners (pair forkedTable baseTable)

def Clear (p : Schema.Program) (m : Mutex.Machine) (q : Start) :=
  Holds q ∧ WorkerTurn.quietExit p q = some (fun _ => none) ∧ m.dispatch q = .ret Raw.Full.unit

inductive WorkerAt (p : Schema.Program) (m : Mutex.Machine) (a : Table) : Prop where
  | active {q : Start} (slot : a.tasks.read 2 = some (.live 14 q))
      (job : Job p m q) (mu : a.cells.read 1 = some ⟨.mutex,2,EchoLock.stats 0 0⟩)
      (count : a.cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩) : WorkerAt p m a
  | exiting {q : Start} (slot : a.tasks.read 2 = some (.live 14 q)) (exit : Clear p m q)
      (count : a.cells.read 2 = some ⟨.atomic,3,EchoCounter.word 1⟩) : WorkerAt p m a
  | done (slot : a.tasks.read 2 = some (.done 14 Raw.Full.unit))
      (exit : ∃ q, Clear p m q) (count : a.cells.read 2 = some ⟨.atomic,3,EchoCounter.word 1⟩) :
      WorkerAt p m a

inductive ParentAt (m : Mutex.Machine) (name : Nat → Nat) (a : Table) : Prop where
  | convert {q v : Start} (slot : a.tasks.read 1 = some (.live 10 q))
      (before : (Owners.view name).stack q = pair name)
      (after : (Owners.view name).stack v = pair name)
      (move : m.dispatch q = .next v) (cutoff : m.dispatch v = .fault .limit) :
      ParentAt m name a
  | spent {q : Start} (slot : a.tasks.read 1 = some (.live 10 q))
      (held : (Owners.view name).stack q = pair name)
      (cutoff : m.dispatch q = .fault .limit) : ParentAt m name a

structure Station (p : Schema.Program) (m : Mutex.Machine) (name : Nat → Nat) (a : Table) : Prop where
  idx : 2 < a.tasks.next
  parent : ParentAt m name a
  worker : WorkerAt p m a
  vacant : ∀ i, i ≠ 1 → i ≠ 2 → a.tasks.read i = none
  aligned : Aligned (Owners.view name) (book name a) a.tasks

def Outcome (p : Schema.Program) (m : Mutex.Machine) (name : Nat → Nat) (a : Table)
    (out : Choices.State) :=
  out = .fault .limit ∨ ∃ u, out = .running u ∧ Station p m name u ∧
    Update (Owners.view name) (book name a) a.tasks (book name u) u.tasks

def Enabled (p : Schema.Program) (m : Mutex.Machine) (name : Nat → Nat) (a : Table) (i : Nat) :=
  ∃ out, Race.Picks m a i out ∧ Outcome p m name a out

variable {p : Schema.Program} {m : Mutex.Machine} {name : Nat → Nat} {a u : Table} {q v : Start}

theorem WorkerAt.kept (h : WorkerAt p m a) (v : Start) : WorkerAt p m (a.resume 1 10 v) := by
  cases h with
  | active slot job mu count => exact .active slot job mu count
  | exiting slot exit count => exact .exiting slot exit count
  | done slot exit count => exact .done slot exit count

theorem ParentAt.kept (h : ParentAt m name a) (same : u.tasks.read 1 = a.tasks.read 1) :
    ParentAt m name u := by
  cases h with
  | convert slot before after move cutoff =>
    exact .convert (same.trans slot) before after move cutoff
  | spent slot held cutoff => exact .spent (same.trans slot) held cutoff

theorem Station.parentStep (h : Station p m name a) : Enabled p m name a 1 := by
  cases h.parent with
  | @convert q v slot before after move cutoff =>
    let t := a.resume 1 10 v
    have update : Update (Owners.view name) (book name a) a.tasks (book name a) t.tasks := by
      refine Update.edit (i := 1) (dest := some (.live 10 v)) (Nat.lt_trans (by decide) h.idx) ?_
      rw [slot]
      simp only [View.ids,before,after]
      exact SharedHeap.Balance.refl h.aligned.good _
    have vacant : ∀ i, i ≠ 1 → i ≠ 2 → t.tasks.read i = none := by
      intro i hi hj
      change (if i = 1 then _ else a.tasks.read i) = _
      rw [if_neg hi,h.vacant i hi hj]
    have next : Station p m name t :=
      ⟨h.idx,.spent (q := v) rfl after cutoff,h.worker.kept v,vacant,(preserve h.aligned update).1⟩
    refine ⟨.running t,?_,.inr ⟨t,rfl,next,update⟩⟩
    intro out
    constructor
    · rintro ⟨_,_,live,fire⟩
      cases Option.some.inj (live.symm.trans slot)
      rw [move] at fire
      cases fire
      rfl
    · rintro rfl; exact ⟨10,q,slot,by rw [move]; exact .next⟩
  | @spent q slot held cutoff =>
    refine ⟨.fault .limit,?_,.inl rfl⟩
    intro out
    constructor
    · rintro ⟨_,_,live,fire⟩
      cases Option.some.inj (live.symm.trans slot)
      rw [cutoff] at fire
      cases fire
      rfl
    · rintro rfl; exact ⟨10,q,slot,by rw [cutoff]; exact .fault⟩

#print axioms WorkerAt.kept
#print axioms ParentAt.kept
#print axioms Station.parentStep
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry
