import HostTaskSegmentBudget
import HostTaskSegmentProgress

/-! Compute every enabled result with the actual mutex reply.
    A failed prefix disproves safety. A successful closed check
    also bounds every running log, for every scheduler. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Mutex (Start generic)
open Mutex.Accept
open Mutex.Accept.Continuous.Duration
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Rounds (Log freshPool)
open Coverage.Transcript.Startup.Offset.Alone (Safe)
variable {q v : Start} {r t u : Mutex.Table} {xs ys : Events}
    {tag : Nat} {act : Mutex.Act}
    {m : Mutex.Machine} {o : Heap.Oracle}

open Mutex.Accept.Continuous.Signal (Origins select selected)
open Tasks.Selection (readCell_iff resultAt_iff)
open Rounds (lockAnswer)

def test (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine) :=
  inspect p b m (Segments.progress p b m)

def decideEnd (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine) :=
  Segments.finish p b m (Segments.progress p b m)

theorem liveModel (origin : Origins p b m) : Inspects m (Segments.progress p b m) :=
  fun _ rows => progress_iff origin rows

theorem testAll (origin : Origins p b m) (law : ListenerRules p b m) (one : Single r) :
    Coverage.Transcript.Startup.Offset.Alone.Safe m (.running r) ↔
      ∀ n, test p b m n r = true :=
  everyDepth origin law (liveModel origin) one

theorem refuted (origin : Origins p b m) (law : ListenerRules p b m) (one : Single r)
    (no : test p b m n r = false) :
    ¬ Coverage.Transcript.Startup.Offset.Alone.Safe m (.running r) := by
  intro safe
  exact Bool.false_ne_true (no.symm.trans ((testAll origin law one).mp safe n))

theorem decided (origin : Origins p b m) (law : ListenerRules p b m) (one : Single r)
    (ok : decideEnd p b m n r = true) :
    Coverage.Transcript.Startup.Offset.Alone.Safe m (.running r) ∧
      ∀ es u, Log m r es u → (es.map Prod.fst).count 1 < n ∧ es.length < n * (b.steps+1) :=
  ⟨safeEnd origin law (liveModel origin) one ok,fun _ _ run => spent origin law one ok run⟩


#print axioms liveModel
#print axioms testAll
#print axioms refuted
#print axioms decided
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
