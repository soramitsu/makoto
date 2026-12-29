import HostCellFiniteParkWake

/-! Exhibit a scheduler path with a zero load and task 2's actual
    increment and return. Tasks tracks the counter and both stacks.
    The timing of the park and the notification belongs to Delivery. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Park
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

def finished (r : Table) : Table :=
  {r with tasks := r.tasks.put 2 (some (.done 14 Raw.Full.unit))}

private theorem commute (p : Schema.Program) (start : Table) (g w : Start) :
    Detach.result (start.resume 2 14 w) p g 0 = (Detach.result start p g 0).resume 2 14 w := by
  simp only [Detach.result,EchoCounter.after,Tasks.Pool.resume,Tasks.Pool.replaceCell,
    Tasks.Table.put,Tasks.Pool.mk.injEq,Tasks.Table.mk.injEq,true_and,and_true]
  funext i
  by_cases eq : i = 1 <;> simp [eq]

/-- Polling and entering the worker commute. Both paths use the same
    grant, then the very same increment on the joined task table. -/
def Orders (p : Schema.Program) (f : Func) (s : Chain) (g : Start) (r : Table) : Prop :=
  let m := full p f
  ∃ start first second both,
    Tasks.Reachable m (.running s.firstPool) (.running start) ∧
    Choices.Chosen m start 1 (.running first) ∧ Choices.Chosen m first 2 (.running both) ∧
    Choices.Chosen m start 2 (.running second) ∧ Choices.Chosen m second 1 (.running both) ∧
    first.tasks.read 1 = some (.live 10 (Detach.resume p g 0)) ∧
    both.tasks.read 1 = some (.live 10 (Detach.resume p g 0)) ∧
    Again.Count start 0 ∧ Again.Count second 0 ∧ Again.Count both 0 ∧
    Choices.Chosen m both 2 (.running r)

structure Worker (p : Schema.Program) (f : Func) (s : Chain) (g q : Start) (r : Table) : Prop where
  orders : Orders p f s g r
  reached : Tasks.Reachable (full p f) (.running s.firstPool) (.running r)
  parent : r.tasks.read 1 = some (.live 10 (Detach.resume p g 0))
  child : r.tasks.read 2 = some (.live 14 q)
  loaded : (store (Detach.resume p g 0)).locals[46]? = some (EchoCounter.word 0)
  incremented : Again.Count r 1
  target : Wake.exit p q = some (1,fun _ => none)
  returned : (full p f).dispatch q = .ret Raw.Full.unit
  returnStep : Tasks.Step (full p f) (.running r) (.running (finished r))
  retained : (finished r).tasks.read 1 = some (.live 10 (Detach.resume p g 0))
  done : (finished r).tasks.read 2 = some (.done 14 Raw.Full.unit)
  sameCells : (finished r).cells = r.cells

variable {p : Schema.Program} {f decl : Func} {s : Chain} {z child w g : Start}
    {body : EchoStart.Body} {t : Store} {bs : List UInt8}

/-- The concrete witness lets ownership accounting inspect the same
    registry and task cursors as the early poll. -/
def counted (p : Schema.Program) (s : Chain) (z child g w : Start)
    (body : EchoStart.Body) (t : Store) : Table :=
  let loaded := Detach.result (Detach.granted s z child) p g 0
  EchoCounter.after (loaded.resume 2 14 w) 2 14 2 3 .service
    (WorkerTurn.continuation w body t) 0

theorem concrete (cert : Detach.Checked p f s z child g)
    (h : Serving p z child w decl body t) :
    let q := WorkerTurn.continuation w body t 35 (EchoCounter.word 0)
    Worker p f s g q (counted p s z child g w body t) := by
  intro q
  let m := full p f
  let start := Detach.granted s z child
  let loaded := Detach.result start p g 0
  let entered := loaded.resume 2 14 w
  let inc := WorkerTurn.continuation w body t
  let r := EchoCounter.after entered 2 14 2 3 .service inc 0
  obtain ⟨hit,pending⟩ := waiting cert h.initial
  have cell : Again.Count start 0 := pending.count
  obtain ⟨first,live,other,count,_,choose⟩ := Detach.pollStep pending.dispatch pending.parent cell
  have atLoad : loaded.tasks.read 2 = some (.live 14 child) := other.trans rfl
  have hand : m.dispatch child = .next w := Detach.handoff h.handoff h.enter
  have enter : Tasks.Fire m loaded 2 14 (m.dispatch child) (.running entered) := by
    rw [hand]
    exact .next
  have next : Tasks.Step m (.running loaded) (.running entered) := .schedule atLoad enter
  let early := start.resume 2 14 w
  have startChild : start.tasks.read 2 = some (.live 14 child) := rfl
  have advance : Choices.Chosen m start 2 (.running early) := by
    refine ⟨_,_,startChild,?_⟩
    rw [hand]
    exact .next
  have same : early.tasks.read 1 = some (.live 10 (back z Detach.childId)) := pending.parent
  have counter : Again.Count early 0 := cell
  have delayed : Choices.Chosen m early 1 (.running entered) := by
    obtain ⟨_,_,_,_,_,act⟩ := Detach.pollStep pending.dispatch same counter
    exact (act _).2 (congrArg Tasks.State.running (commute p start g w).symm)
  have forward : m.dispatch w = work p w := Detach.forward h.handoff
  obtain ⟨_,_,_,_,_,_,_,entry,_⟩ := h.handoff.controls
  have tick : w.ctrl.ticks = 1 := by rw [entry]; rfl
  have actual : m.dispatch w = .atomic 2 3 (EchoCounter.op .service inc) := by
    simp only [forward,work,tick,show (1 == (20 : Nat)) = false by rfl,Bool.false_eq_true,if_false]
    exact h.fired
  have active : entered.tasks.read 2 = some (.live 14 w) := rfl
  have add : Tasks.Fire m entered 2 14 (m.dispatch w) (.running r) := by
    rw [actual]
    exact (EchoCounter.transition (m := m) (r := entered) rfl count).mpr rfl
  have second : Tasks.Step m (.running entered) (.running r) := .schedule active add
  have orders : Orders p f s g r :=
    ⟨start,loaded,early,entered,hit,(choose _).2 rfl,⟨_,_,atLoad,enter⟩,advance,delayed,
      live,live,cell,counter,count,⟨_,_,active,add⟩⟩
  have inTask : r.tasks.read 2 = some (.live 14 q) := rfl
  obtain ⟨target,ret,_⟩ := h.notify (f := f) 0 (by decide)
  have endStep : Tasks.Step m (.running r) (.running (finished r)) := by
    apply Tasks.Step.schedule inTask
    rw [ret]
    exact .finish (by decide)
  obtain ⟨_,_,_,_,parent,_⟩ := cert.steps
  refine ⟨orders,.step (.step (.step hit first) next) second,live,inTask,(parent.installed 0).2.1,
    ?_,target,ret,endStep,live,rfl,rfl⟩
  rfl

theorem worker (cert : Detach.Checked p f s z child g)
    (h : Serving p z child w decl body t) :
    let q := WorkerTurn.continuation w body t 35 (EchoCounter.word 0)
    ∃ r, Worker p f s g q r := ⟨_,concrete cert h⟩

theorem fromBytes {a u : Start} {b : Raw.Budget}
    (parent : Detach.check bs = some (p,f,s,z,child,g))
    (job : serviceCheck bs = some (p,s,z,child))
    (cut : Detach.Cutoff p f g 0 a u) (tag : declaration p = true)
    (free : hole u 48 = true) (room : 129 ≤ b.steps) :
    (∀ v, Raw.Represents bs v ↔ v = p) ∧
    ∃ q r, Worker p f s g q r ∧
      Tasks.Reachable (full p f) (.running s.firstPool) (.running (finished r)) ∧
      (∀ now cancel timeout, Delivery p b u q now cancel timeout) ∧
      (resume p b u).ctrl.ticks = 129 ∧
      (store (resume p b u)).locals[48]? = some (number 0 .I64) := by
  obtain ⟨unique,cert⟩ := Detach.fromBytes parent
  obtain ⟨_,_,w,decl,body,t,h⟩ := serviceFromBytes job
  obtain ⟨r,selected⟩ := worker cert h
  exact ⟨unique,_,r,selected,.step selected.reached selected.returnStep,
    complete cut tag free room selected.target,(switched cut tag free room).2.1,
    (installed free p b).2.1⟩

#print axioms worker
#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Park
