import HostMixedObservationAdmission
import HostMixedShutdownJointInterrupt

/-! Both return values from the no-deadline park keep a projected
    tape. The interruption wrapper also preserves ordinary actions
    and the successful notification return. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {bs : List UInt8}
    {b : Raw.Budget} {obs target other : Machine.Obs} {o : Heap.Oracle}
    {s : HostBox.Memory obs} {stmt : StmtKind} {c : Raw.Config Raw.Window}

open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Mutex (Start generic)
open Mutex.Accept
variable {q u w : Start} {worker : Raw.Budget} {ops : List Nat}
    {a : Mutex.Act} {m : Mutex.Machine} {r : HostBox.Request emptyObs}

open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept.Continuous
open Listener.Positive (codes)
variable {value : Raw.Full.Value} {level minimum slice : Nat}

theorem Stable.awake (h : Stable q) (reply : Listener.Positive.awake p b q value = some u) :
    Stable u := by
  obtain ⟨f,c,_,_,_,path⟩ := (Listener.Positive.retried reply).trace
  have moved : Stable (Listener.Positive.deliver q c value) := h.same rfl
  exact moved.path path

theorem Stable.receive (h : Stable q) : Kept (Interrupt.receive p b q) := by
  unfold Interrupt.receive Interrupt.checked
  cases yes : Listener.Positive.awake p b q codes.ok with
  | none => rfl
  | some v =>
    cases no : Listener.Positive.awake p b q codes.cancelled with
    | none => rfl
    | some w =>
      have all : node emptyObs ∘ Interrupt.choose v w = Interrupt.choose v w := by
        funext x
        simp only [Function.comp_apply,Interrupt.choose]
        split
        · exact (h.awake yes).fixed
        exact (h.awake no).fixed
      simp only [Kept,Tasks.Transport.action,all]

theorem Closed.interrupt (h : Closed m) :
    Closed (Interrupt.driver p level minimum slice worker m) := by
  apply closed.mpr
  intro v kept
  simp only [Interrupt.driver,Interrupt.action]
  split
  · exact kept.receive
  rcases Signal.checked p worker m v with same | ⟨_,result,_⟩
  · rw [show Signal.action p worker v (m.dispatch v) = m.dispatch v from same]
    exact closed.mp h v kept
  rw [show Signal.action p worker v (m.dispatch v) = .ret Raw.Full.unit from result]
  rfl

#print axioms Stable.awake
#print axioms Stable.receive
#print axioms Closed.interrupt
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
