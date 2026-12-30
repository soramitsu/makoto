import HostMixedFirstImmediate
import HostTaskReplyRefusal

/-! The declined spawn leaves the parent alone. Charge the actual
    counter value returned by the atomic firing. Its old value goes
    to the continuation, while the updated word stays in the cell. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace FirstPair
variable {obs : Machine.Obs} {m : Driver obs} {r : Pool obs}
    {v q c : Node obs} {j : Nat}

open Mutex.Accept
open Listener.Configured (time send frame)
open Listener.Configured.Reply
variable {p : Schema.Program} {caller worker : Raw.Budget} {q₀ u child : Mutex.Start}
    {level minimum slice : Nat} {base : Mutex.Machine} {o : Heap.Oracle}
    {s : Mutex.Table}

open Listener.Configured.Reply.Refusal
variable {x y : Int} {d : Again.Increment} {f : Schema.Func}
    {a : Mutex.Start} {run : Mutex.Machine}

def raised (s : Mutex.Table) (d : Again.Increment) (y : Int) :=
  EchoCounter.after s 1 10 2 3 .failed d.resume y

theorem increment (one : Only s a)
    (request : run.dispatch a = .atomic 2 3 (EchoCounter.op .failed d.resume))
    (add : run.wrap 3 = AtomicWords.add)
    (cell : s.cells.read 2 = some ⟨.atomic,3,EchoCounter.word y⟩) :
    let r := raised s d y
    (Safe run (.running s) ↔ Safe run (.running r)) ∧
      Only r (d.resume 42 (EchoCounter.word y)) ∧
      r.tasks.next = s.tasks.next ∧ r.cells.read 1 = s.cells.read 1 ∧
      r.cells.read 2 = some ⟨.atomic,3,EchoCounter.word (EchoCounter.update .failed y)⟩ := by
  intro r
  have out := Again.afterIncrement (r := s) (d := d) (x := y) (i := 1) (t := 10)
  refine ⟨?_,⟨out.1,fun i ne => (out.2.2.2 i ne).trans (one.2 i ne)⟩,rfl,
    out.2.2.1,out.2.1⟩
  rw [one.enabled,request]
  exact single ((Again.incremented add cell).mpr rfl)
    (fun _ fire => (Again.incremented add cell).mp fire)

#print axioms increment
end FirstPair
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
