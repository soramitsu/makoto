import HostMixedGuard

/-! A reported fault has no running continuation. Retain its exact
    reason while transferring the worker invariant to every move that
    actually produces another running pool. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 8192


namespace Startup.Guard
open HostReserve.VC.Package.Echo.Parent (root emptyObs inputsAt)
open Rounds
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {drivers : Drivers}
    {m base : Mutex.Machine} {r t : Mutex.Table} {b worker : Raw.Budget}
    {a : HostBox.Request emptyObs} {o : Heap.Oracle} {q : Mutex.Start} {act : Mutex.Act}

variable {i tag : Nat} {w : Mutex.Start}

structure Operations (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine) : Prop where
  cells : CellOps p worker m
  birth : ∀ q, BirthAction p q (m.dispatch q)
  hold : ∀ q, OwnsMutex q → Holds (m.dispatch q) ∨ ∃ why, m.dispatch q = .fault why
  wrap : m.wrap 3 = AtomicWords.add
  slots : SlotDriver m

theorem transfer (setup : Setup p worker base) (slots : SlotDriver base)
    (wrap : m.wrap 3 = base.wrap 3) (relation : ∀ q, Effect q (base.dispatch q) (m.dispatch q)) :
    Operations p worker m := by
  refine ⟨?_,?_,?_,wrap.trans setup.wrap,?_⟩
  · intro q
    have old := setup.cells q
    have h := relation q
    generalize base.dispatch q = previous at h old
    generalize m.dispatch q = next at h ⊢
    cases h
    · exact old
    all_goals exact ⟨trivial,trivial⟩
  · intro q
    have old := setup.pool.birth q
    have h := relation q
    generalize base.dispatch q = previous at h old
    generalize m.dispatch q = next at h ⊢
    cases h
    · exact old
    all_goals trivial
  · intro q owned
    have old := setup.pool.hold q owned
    have h := relation q
    generalize base.dispatch q = previous at h old
    generalize m.dispatch q = next at h ⊢
    cases h with
    | same => exact .inl old
    | fault why => exact .inr ⟨why,rfl⟩
    | ret => exact .inl trivial
    | next w keep =>
      obtain ⟨id,hit⟩ := owned
      exact .inl ⟨id,keep.trans hit⟩
  · intro q live
    have old := slots q live
    have h := relation q
    generalize base.dispatch q = previous at h old
    generalize m.dispatch q = next at h ⊢
    cases h
    · exact old
    · trivial
    · trivial
    · rename_i keep
      exact live.kept keep

theorem operations (p : Schema.Program) (a : HostBox.Request emptyObs)
    (worker : Raw.Budget) (o : Heap.Oracle) : Operations p worker (guardedRun p a worker o) := by
  have slot : SlotDriver (scheduled p a worker) := fun _ live => live.scheduled
  exact transfer (retarget (u := o) (provisionSetup (p := p) (a := a) (worker := worker)))
    (slotDriver (u := o) slot) rfl (actions p a worker o)

theorem carried (ops : Operations p worker m) (h : Carrying r)
    (live : r.tasks.read i = some (.live tag q)) (hit : Tasks.Fire m r i tag (m.dispatch q) (.running t)) :
    Carrying t := by
  have delta := mutation (ops.birth _) (h.active live).2.1 hit
  refine ⟨delta.forward h.toRoster live,?_⟩
  intro j w low read
  by_cases same : j = i
  · subst j
    have owned := h.held low ((h.active live).2.2.2 (by omega) ▸ live)
    rcases ops.hold q owned with keep | ⟨why,problem⟩
    · exact keep.returned hit read
    · rw [problem] at hit
      cases hit
  by_cases fresh : j = r.tasks.next
  · subst j
    rcases delta.next with ⟨_,unchanged⟩ | ⟨_,child,_,_,born,created⟩
    · rw [unchanged,h.empty _ (Nat.le_refl _)] at read
      contradiction
    rw [created] at read
    cases read
    exact ⟨1,born.2.2.1⟩
  rw [delta.kept j same fresh] at read
  exact h.held low read

#print axioms transfer
#print axioms operations
#print axioms carried
end Startup.Guard
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
