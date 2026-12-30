import HostWorkerSharedAdjusted

/-! The issued atomic action and the worker return share one
    registry. A wrap at the first firing is retained at the second.
    The firing premise records which action the dispatcher issued. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y old : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}

open Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
variable {m : Mutex.Machine} {i level minimum slice : Nat} {r : Table}

def updated (r : Table) (i : Nat) (k : Start) (old : Int) :=
  (r.resume i 14 k).replaceCell 2
    (some ⟨.atomic,3,EchoCounter.word ((old+1) % (2:Int)^64)⟩)

theorem Completion.afterFire (h : Completion p body b x y q w t)
    (returns : Retirement p b (resumed w body x t old) y)
    (law : ListenerRules p b m) (waiter : y = 0 ∨ y = 1)
    (child : i ≠ 1) (wrap : m.wrap 3 = AtomicWords.add)
    (found : r.cells.read 2 = some ⟨.atomic,3,EchoCounter.word old⟩) :
    let d := Interrupt.driver p level minimum slice b m
    let k := resumed w body x t old
    let u := updated r i k old
    let last := Signal.done u i
    (∀ out, Tasks.Fire d r i 14 (.atomic 2 3 (EchoCounter.op .service (resume w body x t))) out ↔
      out = .running u) ∧
    Tasks.Step d (.running u) (.running last) ∧
    last.tasks.read i = some (.done 14 Raw.Full.unit) ∧
    (∀ j, j ≠ i → last.tasks.read j = r.tasks.read j) ∧
    last.cells.read 2 = some ⟨.atomic,3,EchoCounter.word ((old+1) % (2:Int)^64)⟩ ∧
    ∀ j, j ≠ 2 → last.cells.read j = r.cells.read j := by
  intro d k u last
  have live : u.tasks.read i = some (.live 14 k) := by
    simp [u,updated,Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put]
  have turn := returns.scheduled (level := level) (minimum := minimum) (slice := slice)
    law rfl waiter child live
  refine ⟨fun out => h.fire d r i old out wrap found,turn.2.1,turn.2.2.1,?_,?_,?_⟩
  · intro j ne
    rw [show last.tasks.read j = u.tasks.read j from turn.2.2.2.1 j ne]
    simp [u,updated,Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put,ne]
  · simp [last,Signal.done,u,updated,Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put]
  intro j ne
  simp [last,Signal.done,u,updated,Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put,ne]

#print axioms Completion.afterFire
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
