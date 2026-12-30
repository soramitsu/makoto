import HostMixedShutdownWorkerForwardSync
import HostMixedShutdownWorkerForwardBudget

/-! The independently checked handoff and the continuously searched
    worker agree on every store component, including ghost slots. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

namespace Walk
variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}
    {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {c d e : Config} {m u v : Mem} {n r : Nat}


theorem sameStore {u : Store}
    (a : receive p b q = some (false,opened w body x t))
    (d : receive p b q = some (false,opened w body x u)) : t = u := by
  have eq := (Prod.mk.inj (Option.some.inj (a.symm.trans d))).2
  exact congrArg (fun v : Start => v.data.host.calls.live.store) eq

theorem fromPositive [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (h : Layout p g body sp b x y w) (tested : statusTypes p = true) (types : extentTypes p = true)
    (pos : 0 < x) (waiter : y = 0 ∨ y = 1) (room : 22 ≤ b.steps)
    (yes : 0 < (reply w x).status) :
    ∃ t, receive p b q = some (false,opened w body x t) ∧
      EchoHandoff.Opened (EchoStart.initialized x y) t x (EchoStart.bytes 4096) 0 1 (reply w x) ∧
      typed p g t = true ∧ Before p g b 25 w (opened w body x t) := by
  have eff := h.passing tested yes
  have done := h.counted point eff types yes
  have reset := h.reset point done.clear done.typedGot
  have hit := openedAt call point h (eff.trace done reset) pos waiter room yes
  obtain ⟨a,hit',opened'⟩ := positive call point pos waiter room yes
  have same := sameStore hit' hit
  rw [same] at opened'
  refine ⟨EchoHandoff.initial (got w x y),hit,opened',reset.typedStop,toOpened h room ?_⟩
  exact h.initialize.chain (h.loop.chain (h.round.chain ((h.passGuard eff).chain
    (h.advance point eff done reset room))))

#print axioms sameStore
#print axioms fromPositive
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
