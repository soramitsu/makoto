import HostGrantedPublishSlots

/-! Join the two triples at the actual instruction-18 node.
    A cursor-neutral lowering can be used for the shallow reader. -/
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
open Shallow.Wrap (lowerNode)
local notation "v0" => node z r x q addr y
local notation "v1" => registered p z.budget v0 job 1
local notation "v2" => FirstWrap.publishedAt p z v0 job
local notation "v3" => Counter.start p z r x q addr y job
local notation "v4" => registered p z.budget v3 (Counter.request v3) 2
local notation "v5" => Counter.output p z v3
local notation "v6" => Counter.parentAt v0 job (Decision.code r x q)


def Triple (m : Mutex.Machine) (i : Nat) (a b c d : Mutex.Start) :=
  Edge m a b i (i+1) ∧ Edge m b c (i+1) (i+1) ∧ Edge m c d (i+1) (i+1)

theorem triple {cell : Tasks.Cell Raw.Full.Value} {next : Nat → Mutex.Start}
    (first : m.dispatch a = .newCell cell next)
    (second : m.dispatch (next i) = .next b)
    (third : m.dispatch b = .next c)
    (one : Again.atPC a ≠ 72) (two : Again.atPC (next i) ≠ 72)
    (three : Again.atPC b ≠ 72) :
    Triple (Interrupt.driver p level minimum slice worker m) i a (next i) b c :=
  ⟨create one first,resume two second,resume three third⟩

theorem combine {F : Mutex.Start → Mutex.Start}
    (cells : Layout p z r x q addr y job)
    (same : ∀ a, slots (F a) = slots a)
    (first : Triple m 1 (F v0) (F v1) (F v2) (F v3))
    (second : Triple m 2 (F v3) (F v4) (F v5) (F v6)) :
    Route m 1 (F v0) initial plan := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := cells
  obtain ⟨a,b,c⟩ := first
  obtain ⟨d,e,f⟩ := second
  exact .more ((same _).trans h0) a (.more ((same _).trans h1) b
    (.more ((same _).trans h2) c (.more ((same _).trans h3) d
    (.more ((same _).trans h4) e (.more ((same _).trans h5) f
    (.done ((same _).trans h6)))))))

#print axioms triple
#print axioms combine
end Automatic

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
