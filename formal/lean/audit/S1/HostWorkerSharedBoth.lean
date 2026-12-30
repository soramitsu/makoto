import HostWorkerSharedRetirement

/-! Relate the issued fetch-add and its local return to the task
    action for every unsigned result. The receive is the only
    preceding store whose type check is still needed here. -/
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

def TypedStop (p : Schema.Program) (g : Func) (body : EchoStart.Body) (b : Raw.Budget)
    (q w : Start) (x : Int) :=
  ∀ t, receive p b q = some (true,closing w body x t) → typed p g t = true

theorem typedClose (sites : EchoClose.Bundle p g loc body.code counter)
    (live : EchoClose.Live t x y) (good : typed p g t = true) :
    typed p g (EchoClose.saved t (second w x).status) = true := by
  have start : EchoClose.Start p g t x y :=
    ⟨good,live.socketAt,live.parentAt,live.open33,live.tickets,fun i _ hi => live.vacant i hi⟩
  exact (EchoClose.steps (old := 0) (w := (after w x t).world) sites.shape start
    (w.data.host.tape 1 (EchoClose.net x)).property (by decide)).local34

theorem both [Meaning] (h : Prefix p f g decl body b x y z q w)
    (worker : EchoStart.Worker p g body sp)
    (sites : EchoClose.Bundle p g loc body.code counter)
    (accepted : EchoClose.accepts p = true) (waiter : y = 0 ∨ y = 1)
    (depth : 1 < b.depth) (room : 27 + (decide (y ≠ 0)).toNat ≤ b.steps)
    (no : (z.data.host.tape 0 (request x)).val.status ≤ 0)
    (typedInput : TypedStop p g body b q w x) :
    ∃ t, Completion p body b x y q w t ∧
      ∀ old, Raw.Data.inRange .U64 old = true →
        Retirement p b (resumed w body x t old) y := by
  have miss : ¬ 0 < (reply w x).status := by rw [h.requested]; omega
  obtain ⟨t,run⟩ := h.ran
  rw [if_neg miss] at run
  obtain ⟨ran,_,_,live,asked⟩ := run
  have typedAt := typedClose (w := w) sites live (typedInput t ran)
  exact ⟨t,⟨ran,asked,fun _ _ _ _ _ wrap found => atomic wrap found,
    fun _ range => leaves h.transferred worker sites live accepted waiter range room⟩,
    fun _ range => retire h.transferred worker sites live accepted range typedAt depth room⟩

#print axioms typedClose
#print axioms both
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
