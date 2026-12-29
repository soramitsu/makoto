import HostCellRelayFiring

/-! Protect every continuing state of the granted scheduler. The
    worker can be selected independently of the parent. Its slot has
    exactly the two current references or a checked unit result. -/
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
    {a u : Table} {out : Choices.State} {n i : Nat}

theorem Station.moves (h : Station p m name a)
    (step : Tasks.Step m (.running a) out) : Outcome p m name a out := by
  cases step with
  | @schedule _ j t q _ slot fire =>
    have current : Choices.Chosen m a j out := ⟨_,_,slot,fire⟩
    by_cases one : j = 1
    · subst j
      obtain ⟨v,go,safe⟩ := h.parentStep
      rwa [(go _).mp current]
    by_cases two : j = 2
    · subst j
      rcases h.workerStep with ⟨v,go,safe⟩|done
      · rwa [(go _).mp current]
      rw [done] at slot
      cases slot
    rw [h.vacant j one two] at slot
    contradiction

theorem Station.reachable (h : Station p m name a)
    (path : Tasks.Reachable m (.running a) out) :
    out = .fault .limit ∨ ∃ t, out = .running t ∧ Station p m name t := by
  induction path with
  | refl => exact .inr ⟨a,rfl,h⟩
  | step _ step ih =>
    rcases ih with rfl|⟨t,rfl,prior⟩
    · cases step
    rcases prior.moves step with rfl|⟨u,rfl,current,_⟩
    · exact .inl rfl
    exact .inr ⟨u,rfl,current⟩

theorem Station.selected (h : Station p m name a) {d : Choices.Decision}
    (allowed : Tasks.Selection.Permitted m a i d)
    (step : Tasks.Selection.select m a i d = some u) :
    Station p m name u ∧ Update (Owners.view name) (book name a) a.tasks (book name u) u.tasks := by
  obtain ⟨_,_,slot,fire⟩ := Tasks.Selection.selected_iff.mp ⟨d,allowed,step⟩
  rcases h.moves (.schedule slot fire) with bad|⟨r,eq,now,change⟩
  · contradiction
  cases eq
  exact ⟨now,change⟩

def Accounted (p : Schema.Program) (m : Mutex.Machine) (name : Nat → Nat) (a : Table) :=
  (∃ q, a.tasks.read 2 = some (.live 14 q) ∧ Holds q ∧ Enabled p m name a 2 ∧
    ∀ id, (Owners.view name).count a.tasks id = (pair name).count id * 2) ∨
  (a.tasks.read 2 = some (.done 14 Raw.Full.unit) ∧
    (∃ q, Clear p m q) ∧ a.cells.read 2 = some ⟨.atomic,3,EchoCounter.word 1⟩ ∧
    ∀ id, (Owners.view name).count a.tasks id = (pair name).count id)

theorem Station.accounted (h : Station p m name a) (different : name 1 ≠ name 2) :
    Accounted p m name a := by
  have copy := Owners.copies name different grant
  have live : ∀ q, a.tasks.read 2 = some (.live 14 q) → Holds q → Accounted p m name a := by
    intro q slot held
    rcases h.workerStep with enabled|done
    · refine .inl ⟨q,slot,held,enabled,fun id => ?_⟩
      have copied : (forkedTable name).refs.count id = (pair name ++ pair name).count id :=
        copy.grantedRefs.count_eq _
      have count := h.aligned.count id
      rw [book,slot] at count
      rw [← count,copied,List.count_append,Nat.mul_two]
    rw [done] at slot
    cases slot
  cases h.worker with
  | active slot job _ _ => exact live _ slot job.held
  | exiting slot exit _ => exact live _ slot exit.1
  | done slot exit count =>
    refine .inr ⟨slot,exit,count,fun id => ?_⟩
    have total := h.aligned.count id
    rw [book,slot] at total
    rw [← total]
    change (baseTable name).refs.count id = _
    rw [copy.refs]
    rfl

structure Protected (p : Schema.Program) (m : Mutex.Machine) (name : Nat → Nat)
    (n : Nat) (a : Table) : Prop where
  bounded : Race.Settles m n a
  invariant : ∀ u, Tasks.Reachable m (.running a) (.running u) →
    Station p m name u ∧ Accounted p m name u ∧
      ∀ t, Tasks.Step m (.running u) t → Outcome p m name u t

theorem protect (h : Station p m name a) (different : name 1 ≠ name 2)
    (bound : Race.Ends m n (.running a)) : Protected p m name n a := by
  refine ⟨Race.settles bound,?_⟩
  intro u path
  rcases h.reachable path with bad|⟨t,eq,now⟩
  · contradiction
  cases eq
  exact ⟨now,now.accounted different,fun _ => now.moves⟩

#print axioms Station.moves
#print axioms Station.reachable
#print axioms Station.selected
#print axioms Station.accounted
#print axioms protect
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry
