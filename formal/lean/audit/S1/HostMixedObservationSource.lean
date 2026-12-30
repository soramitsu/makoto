import HostMixedObservationTransport
import HostFlowDynamicZero

/-! For a program whose host calls never read the observation
    function, the reference driver suffices. Its normalized version
    works for all observations. A local closure condition permits
    running the original driver on the projected inputs instead. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {bs : List UInt8}
    {b : Raw.Budget} {obs target other : Machine.Obs} {o : Heap.Oracle}
    {s : HostBox.Memory obs} {stmt : StmtKind} {c : Raw.Config Raw.Window}

open HostReserve.VC.Package.Echo.Parent (emptyObs)
open HostReserve.VC (actual)
open ServiceRows Discharged Binding QuestionText
open Dynamic.Declared.Split.Plan
variable {ms : Reference} {t : Packet} {profile : String} {base : List UInt8}
    {rows : List (List UInt8)}

def Closed (m : Driver emptyObs) :=
  ∀ q, node emptyObs q = q →
    Tasks.Transport.action (node emptyObs) (m.dispatch q) = m.dispatch q

theorem fixed {m : Driver emptyObs} (ok : Closed m) :
    Tasks.Transport.Agrees (node emptyObs) (lift target m) m := by
  refine ⟨fun q => ?_,rfl⟩
  simp only [lift,actions]
  exact (ok _ (collapse q)).symm

def Projected (bs : List UInt8) (p : Schema.Program) (ms : Reference) :=
  ∀ a, Awake a → a.next = 0 → ∀ rs : Machine.Tape emptyObs, tape emptyObs rs = rs →
    ∀ o, let req := actual a o rs
         Runtime p req (ms a) (Dispatch.read bs req)

theorem unlift (read : Raw.decodeAll bs = some p) (ok : accepts p = true)
    (stay : ∀ a, Awake a → a.next = 0 → Closed (ms a)) :
    Base bs p (family ms) ↔ Projected bs p ms := by
  constructor
  · intro all a awake zero rs stable o
    have yes := (runtimeAt read ok (actual a o rs) (fixed (stay a awake zero))).mpr
      (all a awake zero rs o)
    have same : retape emptyObs (actual a o rs) = actual a o rs := by
      simp [retape,actual,stable]
    rw [same] at yes
    exact yes
  intro all a awake zero rs o
  exact (runtimeAt read ok (actual a o rs) (fixed (stay a awake zero))).mp
    (all a awake zero _ (compose rs) o)

theorem source (checked : Generated.check bs = some (p,t,[10]))
    (goals : Generated.AllGoals p t) (entry : entryShape p = true)
    (start : Startup.check p = true) (safe : accepts p = true) :
    Base bs p (family ms) ↔ Certified bs p (Offset.relative (family ms)) :=
  (single (Generated.accepted.mp checked).1 safe).symm.trans
    (Generated.zeroBased checked goals entry start)

theorem replayed (yes : Generated.replay bs profile base rows = some (p,t,[10]))
    (entry : entryShape p = true) (start : Startup.check p = true)
    (safe : accepts p = true) :
    Base bs p (family ms) ↔ Certified bs p (Offset.relative (family ms)) :=
  source (Generated.rechecked yes).1 (Generated.independent yes).2.2.2.1 entry start safe

#print axioms fixed
#print axioms unlift
#print axioms source
#print axioms replayed
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
