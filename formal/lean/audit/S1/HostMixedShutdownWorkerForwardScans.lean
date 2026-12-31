import HostMixedShutdownWorkerForwardLink
import HostMixedShutdownWorkerEvaluate

/-! Reduce the activated worker obligation to the actual scanner entry.
    The same checked lock allowance works from either cursor. -/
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
variable {f g frame sender : Func} {decl : Out} {body : EchoStart.Body}
    {sp : Span} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {loc : Nat → Span} {ops : EchoCounter.Site → Stmt} {x : Int} {z : Mutex.Start}

variable {bs : List UInt8}

def Scans (p : Schema.Program) (worker : Raw.Budget) : Prop :=
  ∀ [Meaning] {f g decl body x y z q w},
    Duration.SharedEntry.Prefix p f g decl body worker x y z q w →
    ∀ {frame sender sp sites inner}, EchoHandoff.Bridge p g frame sender body sp sites inner →
    ∀ {loc ops}, EchoClose.Bundle p g loc body.code ops → EchoClose.accepts p = true →
    0 < x → (y = 0 ∨ y = 1) → 1 < worker.depth → 22 ≤ worker.steps →
    0 < (Duration.SharedEntry.reply w x).status →
    ∀ a, Duration.SharedEntry.receive p worker q = some (false,Duration.SharedEntry.opened w body x a) →
      EchoHandoff.Opened (EchoStart.initialized x y) a x (EchoStart.bytes 4096) 0 1 (Duration.SharedEntry.reply w x) →
      typed p g a = true →
      evaluate p worker y (Duration.SharedEntry.opened w body x a) = true

theorem rewind (prior : Walk.Before p g worker i w q) (ok : accepts p worker n y q = true) :
    accepts p worker n y w = true := by
  obtain ⟨⟨a,l⟩,hit,check⟩ := (Option.any_eq_true ..).mp ok
  exact (Option.any_eq_true ..).mpr ⟨_,prior.longest hit,check⟩

theorem Scans.workerPath [Meaning] (scan : Scans p worker)
    (program : Duration.SharedEntry.inspect bs = some p)
    (tested : statusTypes p = true) (types : Walk.extentTypes p = true)
    (h : Listener.Configured.Dispatches p d worker v z c)
    (socket : (store v).locals[27]? = some (number x .I64))
    (parent : (store v).locals[21]? = some (number y .U64))
    (pos : 0 < x) (signed : Raw.Data.inRange .I64 x = true) (waiter : y = 0 ∨ y = 1)
    (depth : 1 < worker.depth) (room : 22 ≤ worker.steps)
    (yes : 0 < (v.data.host.tape 0 (Duration.SharedEntry.request x)).val.status) :
    ∀ w, Duration.activate p worker c = some w → ∃ n, accepts p worker n y w = true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,entry,point,bundle,accepted⟩ := Duration.SharedEntry.inspected program
  obtain ⟨q,w,ran⟩ := Duration.SharedEntry.first (b := worker) entry point bundle accepted
    pos signed waiter z room depth
  obtain ⟨_,rfl⟩ := sentSpawn h socket parent ran.transferred.raw
  intro a active
  cases Option.some.inj (ran.active.symm.trans active)
  have layout := Walk.layout ran.transferred point.worker bundle depth (by omega)
  have positive : 0 < (Duration.SharedEntry.reply w x).status := by rw [ran.requested,h.memory];exact yes
  obtain ⟨u,arrived,started,safe,before⟩ :=
    Walk.fromPositive ran.transferred point layout tested types pos waiter room positive
  obtain ⟨n,hit⟩ := evaluated.mp
    (scan ran point bundle accepted pos waiter depth room positive u arrived started safe)
  exact ⟨n,rewind before hit⟩

#print axioms rewind
#print axioms Scans.workerPath
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
