import HostMixedShutdownWorkerSent

/-! A configured grant admitting no first payload has one activation,
    one shared addition and the retirement selected by the captured waiter. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Workers
open Mutex.Accept
open Duration.SharedEntry (Retirement)
variable {i tag n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {q w c : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {r t : Mutex.Table} {d : Raw.Budget} {y : Int}

open Duration.SharedEntry
variable {bs : List UInt8} {x : Int} {z : Mutex.Start}
local notation "system" => PoolCounter.installed p service level minimum slice worker caller o

theorem read [Meaning] (program : Duration.SharedEntry.inspect bs = some p)
    (tested : statusTypes p = true) (code : Duration.layout p = true)
    (clear : Duration.clearEntry p = true)
    (h : Listener.Configured.Dispatches p d worker v z c)
    (socket : (store v).locals[27]? = some (number x .I64))
    (parent : (store v).locals[21]? = some (number y .U64))
    (pos : 0 < x) (signed : Raw.Data.inRange .I64 x = true) (waiter : y = 0 ∨ y = 1)
    (depth : 1 < worker.depth) (room : 27 + (decide (y ≠ 0)).toNat ≤ worker.steps)
    (no : (v.data.host.tape 0 (Duration.SharedEntry.request x)).val.status ≤ 0) :
    Reads p worker system c y := by
  obtain ⟨_,f,decl,g,_,_,body,_,_,_,_,_,entry,point,sites,accepted⟩ := Duration.SharedEntry.inspected program
  obtain ⟨q,w,ran⟩ := Duration.SharedEntry.first (b := worker) entry point sites accepted pos signed waiter z
    (by omega) depth
  obtain ⟨fresh,rfl⟩ := sentSpawn h socket parent ran.transferred.raw
  exact (activated ran point sites accepted tested pos waiter depth room
    (by rw [h.memory];exact no) (rules code clear) (start fresh clear ran.active)).2

#print axioms read
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
