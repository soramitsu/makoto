import HostCellWorkerOwners

/-! Count shared roots after the counter increment, before and after
    completion. The parent may perform its option conversion between
    these two states. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decision
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Choices Owners SharedHeap.Schedule
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {m : Mutex.Machine} {a u : Table} {name : Nat → Nat} {q v : Start}
    {out : Choices.State} {p : Schema.Program} {s : Chain} {o : Heap.Oracle} {k : Nat}
    {z w child launch : Start} {b : Goal.EchoStart.Body} {g : Func} {accept deny : Post.Config}

structure Retains (name : Nat → Nat) (m : Mutex.Machine) (a : Table) : Prop where
  ready : Ending m a
  size : a.tasks.next = 3
  parent : ∀ q, a.tasks.read 1 = some (.live 10 q) →
    (Owners.view name).stack q = pair name ∧ ∀ t, m.dispatch q = .next t → (Owners.view name).stack t = pair name
  worker : ∀ v, a.tasks.read 2 = some (.live 14 v) → (Owners.view name).stack v = pair name

theorem Retains.advance (h : Retains name m a) (step : Tasks.Step m (.running a) (.running u)) :
    Retains name m u := by
  have ready : Ending m u := h.ready.move step
  obtain ⟨⟨q,parent,wait⟩,right,rest⟩ := h.ready
  cases step with
  | @schedule _ i tag v _ read fire =>
    by_cases first : i = 1
    · subst i
      rw [parent] at read
      cases read
      rcases wait with stop | ⟨next,go,stop⟩
      · rw [stop] at fire; cases fire
      rw [go] at fire
      cases fire
      refine ⟨ready,h.size,?_,h.worker⟩
      intro t read
      change some (.live 10 next : Tasks.Thread Start Raw.Full.Value) = _ at read
      cases read
      exact ⟨(h.parent _ parent).2 next go,fun _ e => by rw [stop] at e; contradiction⟩
    by_cases second : i = 2
    · subst i
      rcases right with done | ⟨t,found,finish⟩
      · rw [done] at read; cases read
      rw [found] at read
      cases read
      rw [finish] at fire
      cases fire
      refine ⟨ready,h.size,h.parent,?_⟩
      intro t read
      change some (.done 14 Raw.Full.unit : Tasks.Thread Start Raw.Full.Value) = _ at read
      cases read
    rw [rest i first second] at read
    contradiction

theorem Retains.later (h : Retains name m a)
    (reach : Tasks.Reachable m (.running a) (.running u)) : Retains name m u := by
  generalize eq : Tasks.State.running u = out at reach
  induction reach generalizing u with
  | refl => cases eq; exact h
  | step prior step ih =>
    rw [← eq] at step
    cases step with
    | schedule live fire => exact (ih rfl).advance (.schedule live fire)

theorem Retains.aligned (h : Retains name m a) (different : name 1 ≠ name 2) :
    (a.tasks.read 2 = some (.done 14 Raw.Full.unit) ∧
      Aligned (Owners.view name) (baseTable name) a.tasks) ∨
    (∃ v, a.tasks.read 2 = some (.live 14 v) ∧
      Aligned (Owners.view name) (forkedTable name) a.tasks ∧
      Update (Owners.view name) (forkedTable name) a.tasks (baseTable name)
        (a.tasks.put 2 (some (.done 14 Raw.Full.unit)))) := by
  obtain ⟨⟨q,parent,_⟩,right,rest⟩ := h.ready
  have count (id : Nat) :
      (Owners.view name).count a.tasks id = (pair name).count id +
        ((Owners.view name).ids (a.tasks.read 2)).count id := by
    unfold View.count
    rw [h.size]
    change 0 + ((Owners.view name).ids (a.tasks.read 0)).count id +
      ((Owners.view name).ids (a.tasks.read 1)).count id + ((Owners.view name).ids (a.tasks.read 2)).count id = _
    rw [rest 0 (by decide) (by decide),parent]
    simp only [View.ids,(h.parent _ parent).1,List.count_nil,Nat.zero_add]
  have copy := copies name different (fun _ => true)
  rcases right with done | ⟨v,live,_⟩
  · refine .inl ⟨done,copy.good,fun id => ?_⟩
    rw [count,done,copy.refs]
    change _ = _ + List.count id []
    rw [List.count_nil,Nat.add_zero]
    rfl
  · have good : Aligned (Owners.view name) (forkedTable name) a.tasks := by
      refine ⟨copy.grant.kept.1,fun id => ?_⟩
      rw [count,live,copy.grantedRefs.count_eq,List.count_append]
      simp only [View.ids,h.worker _ live,pair]
    exact .inr ⟨v,live,good,(workerUpdate good (by rw [h.size]; decide) live (h.worker _ live)).1⟩

#print axioms Retains.advance
#print axioms Retains.later
#print axioms Retains.aligned
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decision
