import HostMixedReach
import HostTaskClockAllocation

/-! Use allocation indices relative to the original entry cursor.
    Every continuation gets its absolute index back. Constructing a
    cell and testing its shared wrapper commute with this change,
    including oracle denials. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 8192


namespace Startup.Offset
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Tasks.Transport (Agrees)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {b : Raw.Budget}
    {obs : Machine.Obs} {q : Node obs} {k n : Nat} {o : Heap.Oracle} {m d : Driver obs}
    {a : HostBox.Request obs} {s : Clock.Setup} {worker : Raw.Budget}


def add (k : Nat) (q : Node obs) := {q with data := {q.data with next := k+q.data.next}}

def drop (k : Nat) (q : Node obs) := {q with data := {q.data with next := q.data.next-k}}

def origin (a : HostBox.Request obs) : HostBox.Request obs :=
  {a with next := 0,oracle := fun i => a.oracle (a.next+i)}

def shift (k : Nat) (m : Driver obs) : Driver obs where
  dispatch q := if k ≤ q.data.next then Tasks.Transport.action (add k) (m.dispatch (drop k q))
    else .fault .invalid
  wrap := m.wrap

theorem lower (k : Nat) (q : Node obs) : drop k (add k q) = q := by
  simp [drop,add]

theorem restore (enough : k ≤ q.data.next) : add k (drop k q) = q := by
  simp [drop,add,Nat.add_sub_of_le enough]

theorem shifted (k : Nat) (m : Driver obs) : Agrees (add k) m (shift k m) := by
  refine ⟨fun q => ?_,rfl⟩
  simp only [shift,lower]
  exact if_pos (Nat.le_add_right k q.data.next)

theorem constructor (p : Schema.Program) (b : Raw.Budget) (o : Heap.Oracle)
    (h : Agrees (add k) m d) :
    Agrees (add k) (machine p b (fun i => o (k+i)) m) (machine p b o d) := by
  refine ⟨fun q => ?_,h.wrap⟩
  have mk : make p b (add k q) = make p b q := rfl
  have wr : wrapper p b (add k q) = wrapper p b q := rfl
  simp only [machine,driver,Constructor.fallback,mk,wr,h.dispatch]
  split
  · rfl
  split <;> rfl

#print axioms lower
#print axioms restore
#print axioms shifted
#print axioms constructor
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
