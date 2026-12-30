import HostWorkerSharedDispatch

/-! Complete the worker selected in the live table. The positive
    transition retires exactly that worker and applies the listener
    wake on the same turn. The ordinary action still faults. -/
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

variable {m : Mutex.Machine} {i : Nat} {j : Signal.Joint}

theorem retireAndWake [Meaning] (law : ListenerRules p b m)
    (call : Transfer p f g decl body b duo x 1 z q w)
    (worker : EchoStart.Worker p g body sp)
    (sites : EchoClose.Bundle p g loc body.code counter) (live : EchoClose.Live t x 1)
    (accepted : EchoClose.accepts p = true) (range : Raw.Data.inRange .U64 old = true)
    (typedAt : typed p g (EchoClose.saved t (second w x).status) = true)
    (depth : 1 < b.depth) (room : 28 ≤ b.steps)
    (child : i ≠ 1) (target : j.main.id = 1)
    (found : j.pool.tasks.read i = some (.live 14 (resumed w body x t old))) :
    let k := resumed w body x t old
    let next : Signal.Joint := ⟨Signal.done j.pool i,Cooperative.unpark Listener.Positive.codes j.main⟩
    m.dispatch k = .fault .invalid ∧
    Signal.notify p b m j i = some next ∧ Signal.Signalled p b m j i next ∧
    (next.pool.tasks.read i = some (.done 14 Raw.Full.unit)) ∧
    (∀ l, l ≠ i → next.pool.tasks.read l = j.pool.tasks.read l) := by
  intro k next
  have invalid := dispatchNotice (old := old) law call sites live (by omega)
  obtain ⟨_,_,done⟩ := announced call worker sites live accepted range typedAt depth room
  have fire := Signal.completion found child invalid done
  have hit : Signal.notify p b m j i = some next := by
    obtain ⟨⟨c,u⟩,posted,last⟩ := Option.bind_eq_some_iff.mp done
    simp only [Signal.notify,Signal.send,if_pos child,found,invalid,bne_iff_ne,target,
      beq_self_eq_true,guard,ite_true,Option.bind_eq_bind,pure,Option.bind_some,posted,last]
    rfl
  exact ⟨invalid,hit,Signal.signalled hit,fire.2.2.2.1,fire.2.2.1⟩

#print axioms retireAndWake
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
