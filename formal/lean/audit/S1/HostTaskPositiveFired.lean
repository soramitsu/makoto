import HostTaskPositiveLoad

/-! The result word is read from the scheduled registry without
    incrementing it. Storing that result is a real Core assignment, and
    the subsequent guard compares it against the accepted count. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start generic)
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {q v w u : Start}
    {xs : List Nat} {n : Nat} {x : Int}
variable {t r g : Start} {a : Limit}

variable {act : Mutex.Act}

theorem Request.firing (h : Request p b g act) {m : Mutex.Machine} {s : Mutex.Table}
    (wrap : m.wrap 3 = AtomicWords.add)
    (cell : s.cells.read 2 = some ⟨.atomic,3,EchoCounter.word x⟩) (out : Choices.State) :
    Tasks.Fire m s 1 10 act out ↔
    out = .running (EchoCounter.after s 1 10 2 3 .poll (save p b g) x) := by
  rw [h.result]
  exact EchoCounter.transition wrap cell

theorem Request.installed (h : Request p b g act) (limit : Met g a) (f : Func) (x : Int) :
    let node := resume p b g x
    Raw.Full.assign (store g) ⟨46,[]⟩ (EchoCounter.word x) = some (store node) ∧
      (store node).locals[46]? = some (EchoCounter.word x) ∧
      (store node).locals[22]? = some (EchoCounter.word a.count) ∧
      EchoCounter.decision f (store g) x = .ok (decide (x ≥ a.count)) ∧
      node.ctrl.ticks = g.ctrl.ticks+1 ∧ Kept g node ∧ (Separate g → Separate node) := by
  intro node
  obtain ⟨free,none⟩ := Positive.writable h.writable.1
  have slot : (store g).locals[22]? = some (EchoCounter.word a.count) :=
    (untouched limit.values).2.1
  obtain ⟨assigned,read,other⟩ := EchoCounter.installed free (EchoCounter.wordLive x)
  refine ⟨assigned,read,(other 22 (by decide)).trans slot,
    EchoCounter.guardResult f x slot free (Positive.writable h.writable.2).1,
    h.time,⟨rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  intro sep i held
  have ne : i ≠ 46 := by
    rintro rfl
    change (g.aux 46).isSome = true at held
    rw [none] at held
    contradiction
  exact (other i ne).trans (sep i held)

theorem returned (p : Schema.Program) (b : Raw.Budget) (g : Start) (s : Mutex.Table) (x : Int) :
    let t := EchoCounter.after s 1 10 2 3 .poll (save p b g) x
    t.tasks.read 1 = some (.live 10 (resume p b g x)) ∧
    t.cells.read 2 = some ⟨.atomic,3,EchoCounter.word x⟩ ∧
    (∀ i, i ≠ 2 → t.cells.read i = s.cells.read i) ∧
    (∀ i, i ≠ 1 → t.tasks.read i = s.tasks.read i) := by
  intro t
  refine ⟨EchoCounter.continued,EchoCounter.contents,fun _ ne => EchoCounter.other ne,?_⟩
  intro i ne
  simp [t,EchoCounter.after,Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put,ne]

#print axioms Request.firing
#print axioms Request.installed
#print axioms returned

end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
