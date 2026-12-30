import HostGrantedPublishEdges

/-! On the six actual constructor nodes, read the complete
    auxiliary frame and allocation cursor. Lowering the memory of
    a two-frame request leaves all three observations unchanged. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Mutex.Accept.Continuous
open Mutex.Accept
open Passage.Frontier.ListenerSteps
open Publication (reader readSetup)
variable {p : Schema.Program} {level minimum slice : Nat} {worker : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service req : HostBox.Request emptyObs}
    {r : Sample emptyObs} {x : Second emptyObs} {q : Decision.Plan} {addr : Int}
    {y : Trial emptyObs} {job : Constructor.Request} {bs : List UInt8}

namespace Passage.Frontier.ListenerSteps.Balance.Handles

namespace Metered

open Projected.Grant
open Raw.Full.SharedHeap.Schedule Raw.Full.SharedHeap.Schedule.Lifetime
namespace Automatic
variable {s t u : Mutex.Table} {a b c d e f : Mutex.Start}
    {n i : Nat} {h k : SharedHeap.State} {cs : List Sweep.Change}

variable {z : HostBox.Request emptyObs} {cap : Nat} {g w : Schema.Func}
open SharedCells
open Shallow.Wrap (lowerNode)
local notation "v0" => node z r x q addr y
local notation "v1" => registered p z.budget v0 job 1
local notation "v2" => FirstWrap.publishedAt p z v0 job
local notation "v3" => Counter.start p z r x q addr y job
local notation "v4" => registered p z.budget v3 (Counter.request v3) 2
local notation "v5" => Counter.output p z v3
local notation "v6" => Counter.parentAt v0 job (Decision.code r x q)


def Layout (p : Schema.Program) (z : HostBox.Request emptyObs)
    (r : Sample emptyObs) (x : Second emptyObs) (q : Decision.Plan)
    (addr : Int) (y : Trial emptyObs) (job : Constructor.Request) :=
  slots (node z r x q addr y) = initial ∧
  slots (registered p z.budget (node z r x q addr y) job 1) = initial ∧
  slots (FirstWrap.publishedAt p z (node z r x q addr y) job) = firstCell ∧
  slots (Counter.start p z r x q addr y job) = firstCell ∧
  slots (registered p z.budget (Counter.start p z r x q addr y job)
    (Counter.request (Counter.start p z r x q addr y job)) 2) = firstCell ∧
  slots (Counter.output p z (Counter.start p z r x q addr y job)) = secondCell ∧
  slots (Counter.parentAt (node z r x q addr y) job (Decision.code r x q)) = ready

theorem lower (a : Mutex.Start) : slots (lowerNode a) = slots a := rfl

def read (n : Nat) (u : Makoto.S1.Frame) : Slots :=
  ⟨n,(u 14).isSome,(List.range 48).flatMap fun j => Mutex.Lifetime.refs (100 + ·) (u j)⟩

theorem stamp (a : Mutex.Start) : slots a = read a.data.next a.aux := rfl

theorem layout (zero : z.next = 0) (yes : z.oracle z.next = true)
    (again : z.oracle (z.next+1) = true)
    (which : job.atSite = Decision.instruction)
    (cell : job.cell = ⟨.mutex,2,EchoLock.stats 0 0⟩) :
    Layout p z r x q addr y job := by
  have next : (v0).data.next = z.next := rfl
  have bare : (v0).aux = fun _ => none := rfl
  have first : (v1).data.next = z.next := rfl
  have second : (v4).data.next = z.next+1 := rfl
  have aux1 : (v1).aux = setSlot (fun _ => none) 8
      (some (SharedCells.raw (Mutex.handle 1))) := by
    change setSlot (v0).aux job.atSite.dst (some (SharedCells.raw (ticket job 1))) = _
    rw [bare,which,ticket,cell]
    rfl
  have aux2 : (v2).aux =
      setSlot (setSlot (v1).aux 8 none) 9 (some (.optional (some (SharedCells.wrapped (Mutex.handle 1))))) := by
    change setSlot (setSlot (v1).aux 8 none) 9
      (some (.optional (if z.oracle (v1).data.next then some (SharedCells.wrapped (Mutex.handle 1)) else none))) = _
    rw [first,if_pos yes]
  have aux5 : (v5).aux =
      setSlot (setSlot (v4).aux 13 none) 14 (some (.optional (some (SharedCells.wrapped (EchoShared.counter 2 3))))) := by
    change setSlot (setSlot (v4).aux 13 none) 14
      (some (.optional (if z.oracle (v4).data.next then some (SharedCells.wrapped (EchoShared.counter 2 3)) else none))) = _
    rw [second,if_pos again]
  have aux3 : (v3).aux = setSlot (setSlot (v2).aux 9 none) 12 (some (SharedCells.wrapped (Mutex.handle 1))) := rfl
  have aux4 : (v4).aux = setSlot (v3).aux 13 (some (SharedCells.raw (EchoShared.counter 2 3))) := rfl
  have next2 : (v2).data.next = z.next+1 := rfl
  have next3 : (v3).data.next = z.next+1 := rfl
  have next5 : (v5).data.next = z.next+2 := rfl
  have next6 : (v6).data.next = z.next+2 := rfl
  have aux6 : (v6).aux = Mutex.Accept.fixed := rfl
  simp only [Layout,stamp,next,first,next2,next3,second,next5,next6,zero,bare,
    aux1,aux2,aux3,aux4,aux5,aux6]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms lower
#print axioms stamp
#print axioms layout
end Automatic

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
