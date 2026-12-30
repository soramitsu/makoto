import HostWorkerSharedNotify

/-! Both exit paths start from the same decoded continuation and
    unsigned atomic result. Only a captured waiter requires a wake. -/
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

def Retirement (p : Schema.Program) (b : Raw.Budget) (k : Start) (y : Int) : Prop :=
  ∀ m, ListenerRules p b m →
    (y = 0 → m.dispatch k = .ret Raw.Full.unit ∧
      ∃ last : Raw.Frame Raw.Window, last.fid = 14 ∧ endAt p b k = some ⟨last,[],27⟩) ∧
    (y = 1 → m.dispatch k = .fault .invalid ∧
      (∃ last : Raw.Frame Raw.Window, last.fid = 14 ∧ Signal.finish p b k = some ⟨last,[],28⟩) ∧
      ∀ j : Signal.Joint, ∀ i, i ≠ 1 → j.main.id = 1 →
        j.pool.tasks.read i = some (.live 14 k) →
        let next : Signal.Joint :=
          ⟨Signal.done j.pool i,Cooperative.unpark Listener.Positive.codes j.main⟩
        Signal.notify p b m j i = some next ∧ Signal.Signalled p b m j i next ∧
        next.pool.tasks.read i = some (.done 14 Raw.Full.unit) ∧
        ∀ l, l ≠ i → next.pool.tasks.read l = j.pool.tasks.read l)

theorem retire [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (worker : EchoStart.Worker p g body sp)
    (sites : EchoClose.Bundle p g loc body.code counter) (live : EchoClose.Live t x y)
    (accepted : EchoClose.accepts p = true) (range : Raw.Data.inRange .U64 old = true)
    (typedAt : typed p g (EchoClose.saved t (second w x).status) = true)
    (depth : 1 < b.depth) (room : 27 + (decide (y ≠ 0)).toNat ≤ b.steps) :
    Retirement p b (resumed w body x t old) y := by
  intro m law
  constructor
  · rintro rfl
    exact ⟨dispatchQuiet law call worker sites live accepted range typedAt depth room,
      quiet call worker sites live accepted range typedAt depth room⟩
  rintro rfl
  refine ⟨dispatchNotice law call sites live (by omega),
    announced call worker sites live accepted range typedAt depth room,?_⟩
  intro j i child target found
  exact (retireAndWake law call worker sites live accepted range typedAt depth room
    child target found).2

#print axioms retire
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
