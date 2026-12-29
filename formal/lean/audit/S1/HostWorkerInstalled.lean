import HostWorkerParentGap
import HostWorkerRunAll
import HostTaskVariableInstall

/-! The positive-limit waiter setup changes no worker dispatch and
    creates no child. Transfer the issuance, duration and listener
    selection bounds to the full installed service. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {q v : Start} {m : Mutex.Machine}
    {r t u : Table} {i tag j n : Nat}

open Constructor Entry Dispatch.Rules.Levels Coverage
open Dispatch.Rules.Levels.Rounds (Log CellOps freshPool)
variable {a : HostBox.Request emptyObs} {minimum slice depth k : Nat}
    {o : Heap.Oracle} {xs : Events} {ds : List (Nat × Bool)}

def withWaiter (p : Schema.Program) (a : HostBox.Request emptyObs) (depth minimum slice : Nat)
    (b : Raw.Budget) (k : Nat) (o : Heap.Oracle) : Mutex.Machine :=
  Constructor.machine p (recap a k).budget o
    (Listener.Configured.install p depth minimum slice b (Clock.renew p a minimum slice b))

theorem waiterAgreement :
    WorkerAgreement (withWaiter p a depth minimum slice b k o) p a minimum slice b k o := by
  intro w other
  simp only [withWaiter,service,Constructor.machine,Constructor.driver,Constructor.fallback,
    Listener.Configured.workerAt other,noListener other]

theorem waiterTurn (q : Start) :
    let act := (withWaiter p a depth minimum slice b k o).dispatch q
    Issues p q act ∧ Dispatch.Rules.Levels.Rounds.Origin p b q act ∧
      Dispatch.Rules.Levels.Rounds.CounterOp act := by
  cases setup : Listener.Configured.openAt p depth q with
  | some u =>
    simp only [withWaiter,Listener.Configured.dispatch setup]
    split <;> exact ⟨⟨trivial,trivial⟩,trivial,trivial⟩
  | none =>
    have same : (withWaiter p a depth minimum slice b k o).dispatch q =
        (configured p a depth minimum slice b k o).dispatch q := by
      simp only [withWaiter,configured,Constructor.machine,Constructor.driver,Constructor.fallback,
        Listener.Configured.ordinary setup]
    simp only [same]
    exact ⟨configuredIssued q,configuredCells q⟩

theorem waiterRules (code : layout p = true) (entry : clearEntry p = true) :
    ListenerRules p b (withWaiter p a depth minimum slice b k o) :=
  compatible code entry waiterAgreement (fun w => (waiterTurn w).1)

theorem waiterCells : CellOps p b (withWaiter p a depth minimum slice b k o) :=
  fun w => (waiterTurn w).2

theorem waiterTrace (code : layout p = true) (entry : clearEntry p = true)
    (ran : schedule p b (withWaiter p a depth minimum slice b k o) ds (freshPool q) = some t) :
    ∃ es, Log (withWaiter p a depth minimum slice b k o) (freshPool q) es t ∧
      es.map Prod.fst = ds.map Prod.fst ∧ Tracked p b 2 es t ∧
      ds.length ≤ (ds.map Prod.fst).count 1 * (b.steps+1) := by
  obtain ⟨es,path,same⟩ := scheduledLog waiterCells ran .start
  have law := waiterRules (a := a) (depth := depth) (minimum := minimum) (slice := slice)
    (b := b) (k := k) (o := o) code entry
  refine ⟨es,path,same,law.track (Single.start q) path,?_⟩
  have size := congrArg List.length same
  simp only [List.length_map] at size
  rw [← same,← size]
  exact law.turns (Single.start q) path

#print axioms waiterAgreement
#print axioms waiterTurn
#print axioms waiterRules
#print axioms waiterCells
#print axioms waiterTrace

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
