import HostCellRelayStation

/-! The closure slot can always fire while live. Every continuing
    firing updates the registry projection and preserves the parent.
    A completed slot holds the checked unit value. -/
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
variable {p : Schema.Program} {m : Mutex.Machine} {name : Nat → Nat}
    {a u : Table} {q v : Start}

private theorem refs (held : Holds q) (name : Nat → Nat) :
    (Owners.view name).stack q = pair name := by
  unfold Holds at held
  simp only [Owners.view,Mutex.Lifetime.owners,held]
  rfl

private theorem edit {dest : Option (Tasks.Thread Start Raw.Full.Value)}
    (h : Station p m name a) (slots : u.tasks = a.tasks.put 2 dest)
    (worker : WorkerAt p m u)
    (update : Update (Owners.view name) (book name a) a.tasks (book name u) u.tasks) :
    Outcome p m name a (.running u) := by
  refine .inr ⟨u,rfl,⟨?_,h.parent.kept ?_,worker,?_,(preserve h.aligned update).1⟩,update⟩
  · rw [slots]; exact h.idx
  · rw [slots]; rfl
  intro i hi hj
  rw [slots]
  change (if i = 2 then _ else a.tasks.read i) = _
  rw [if_neg hj,h.vacant i hi hj]

theorem Station.save (h : Station p m name a)
    (slot : a.tasks.read 2 = some (.live 14 q)) (before : Holds q)
    (slots : u.tasks = a.tasks.put 2 (some (.live 14 v))) (after : Holds v)
    (worker : WorkerAt p m u) : Outcome p m name a (.running u) := by
  refine edit h slots worker ?_
  have same : book name u = book name a := by rw [book,book,slot,slots]; rfl
  rw [same,slots]
  refine Update.edit h.idx ?_
  rw [slot]
  simp only [View.ids,refs before name,refs after name]
  exact SharedHeap.Balance.refl h.aligned.good _

theorem Station.exit (h : Station p m name a)
    (slot : a.tasks.read 2 = some (.live 14 q)) (exit : Clear p m q)
    (count : a.cells.read 2 = some ⟨.atomic,3,EchoCounter.word 1⟩) :
    Enabled p m name a 2 := by
  let t : Table := {a with tasks := a.tasks.put 2 (some (.done 14 Raw.Full.unit))}
  have aligned := h.aligned
  rw [book,slot] at aligned
  have update := (Owners.workerUpdate (pool := a) aligned h.idx slot (refs exit.1 name)).1
  refine ⟨.running t,?_,edit (dest := some (.done 14 Raw.Full.unit)) h rfl
    (.done rfl ⟨q,exit⟩ count) ?_⟩
  · intro out
    rw [Race.enabled slot exit.2.2]
    constructor
    · intro run
      cases run with
      | exit main => cases main
      | finish => rfl
    · rintro rfl; exact .finish (by decide)
  rw [book,slot]
  exact update

theorem Station.workerStep (h : Station p m name a) :
    Enabled p m name a 2 ∨ a.tasks.read 2 = some (.done 14 Raw.Full.unit) := by
  cases h.worker with
  | done slot _ _ => exact .inr slot
  | exiting slot exit count => exact .inl (h.exit slot exit count)
  | active slot job mu count =>
    left
    cases job with
    | @next _ v held move tail =>
      exact ⟨_,forward slot move,h.save (v := v) slot held rfl tail.held (.active rfl tail mu count)⟩
    | stop _ spent => exact ⟨_,spent a slot mu,.inl rfl⟩
    | @increment _ v held add saved cleared =>
      exact ⟨_,add.2 a slot count,h.save (v := v) slot held rfl saved
        (.exiting (q := v) rfl ⟨saved,cleared,add.1⟩ rfl)⟩

#print axioms Station.save
#print axioms Station.exit
#print axioms Station.workerStep
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry
