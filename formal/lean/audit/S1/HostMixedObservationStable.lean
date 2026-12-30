import HostMixedObservationSource

/-! Local rules for the continuation condition. A tracked task
    can keep its current tape or consume any finite prefix. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {bs : List UInt8}
    {b : Raw.Budget} {obs target other : Machine.Obs} {o : Heap.Oracle}
    {s : HostBox.Memory obs} {stmt : StmtKind} {c : Raw.Config Raw.Window}

open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {q w : Mutex.Start} {m : Mutex.Machine}

def Stable (q : Mutex.Start) := tape emptyObs q.data.host.tape = q.data.host.tape

def Kept (a : Mutex.Act) := Tasks.Transport.action (node emptyObs) a = a

theorem Stable.fixed (h : Stable q) : node emptyObs q = q := by
  unfold Stable at h
  simp [node,memory,host,h]

theorem Stable.suffix (h : Stable q)
    (eq : w.data.host.tape = fun j => q.data.host.tape (n+j)) : Stable w := by
  unfold Stable at *
  rw [eq]
  funext j
  exact congrFun h (n+j)

theorem Stable.same (h : Stable q) (eq : w.data.host.tape = q.data.host.tape) : Stable w := by
  unfold Stable at *
  rw [eq]
  exact h

theorem stable : Stable q ↔ node emptyObs q = q :=
  ⟨Stable.fixed,fun h => congrArg (fun z : Mutex.Start => z.data.host.tape) h⟩

theorem closed : Closed m ↔ ∀ v, Stable v → Kept (m.dispatch v) := by
  simp only [Closed,stable,Kept]

theorem Stable.next (h : Stable q) : Kept (.next q) := by
  simp [Kept,Tasks.Transport.action,h.fixed]

#print axioms Stable.fixed
#print axioms Stable.suffix
#print axioms Stable.same
#print axioms stable
#print axioms closed
#print axioms Stable.next
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
