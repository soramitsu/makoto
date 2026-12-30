import HostMixedShutdownJointRestartSeeds

/-! Finite depth at each host-return seed, even if the abstract
    host supplies arbitrarily many replies. The depth is derived
    from the real worker accounts, independently for each seed.
    This does not impose a bound on the number of replies. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {level minimum slice : Nat}
    {worker caller : Raw.Budget} {o : Heap.Oracle} {m : Mutex.Machine}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
variable {j u : Signal.Joint} {n added : Nat} {xs : List Nat} {ks : List Turn}

namespace Interrupt.Restart
open Offset.Alone (Safe)
variable {i tag : Nat} {yes : Bool} {v : Mutex.Start}
    {b : Raw.Budget} {s t : Mutex.Table} {z : PoolState emptyObs}

open HostReserve.VC (actual)
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
variable {req service : HostBox.Request emptyObs} {bs observer bytes : List UInt8}
    {doc : Document} {packet : Packet} {ls : List Ukehi.Line} {profile : String}
    {rows : List (List UInt8)} {pick : Profiles.Policy} {extra : Nat} {prior : Drivers}

open Listener.Positive (codes)
open Listener.Configured (time)
variable {x : Raw.Full.Value} {w r : Mutex.Start} {k : Signal.Choice} {now : Nat}

variable {f : Func} {body : Raw.Block} {sp : Shutdown.Spans} {fd : Int}
    {cap total phase : Nat} {a d g : Signal.Joint}
open Drain (Watch Settled)
open PoolCounter (Valid)

local notation "system" => PoolCounter.installed p service level minimum slice worker caller o

def Branches (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (v : Mutex.Start) :=
  ∀ j xs, Visit p level minimum slice worker m v j xs → xs ≠ [] →
    complete p level minimum slice worker m (Drain.remaining worker j xs 3 + 1) j = true

theorem checks (wide : 4 ≤ slice) (code : Duration.layout p = true)
    (entry : Duration.clearEntry p = true)
    (first : Reached p level minimum slice worker system v)
    (base : AllReady p level minimum slice worker system (Signal.fresh v))
    (tested : Branches p level minimum slice worker system v) :
    Checks p level minimum slice worker system
      (fun j => ∃ xs, Visit p level minimum slice worker system v j xs) := by
  constructor
  · rintro j ⟨xs,visit⟩
    obtain ⟨paid,prior⟩ := visit.memory wide code entry first
    apply (unbounded installed (rules code entry) paid).mpr
    rcases prior with ⟨rfl,_⟩ | ⟨⟨valid,_,_,_,_,_,_,src,watch⟩,more⟩
    · exact base
    exact (Drain.checkDepth watch src wide valid code entry paid).2.2.2.mp
      (tested j xs visit more)
  rintro j ⟨xs,visit⟩ ks u n path w live pc x reply
  obtain ⟨r,awake,again⟩ := visit.restart wide code entry first path live pc reply
  exact ⟨r,{id := 1},awake,⟨rfl,rfl,rfl⟩,_,again⟩

theorem finiteTest (wide : 4 ≤ slice) (code : Duration.layout p = true)
    (entry : Duration.clearEntry p = true) (hand : Dispatch.start p req = .handoff v)
    (first : Reached p req.budget.depth minimum slice worker
      (Projection.model p req service minimum slice worker) v)
    (base : Projection.Pass p req service minimum slice worker)
    (tested : Branches p req.budget.depth minimum slice worker
      (Projection.model p req service minimum slice worker) v) :
    Test p req service minimum slice worker := by
  unfold Test
  rw [hand]
  have initial := (Projection.passes code entry).mp base v hand
  exact ⟨_,⟨[],Visit.start⟩,checks wide code entry first initial tested⟩

#print axioms checks
#print axioms finiteTest
end Interrupt.Restart
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
