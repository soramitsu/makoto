import HostMixedShutdownJointRestartVisits

/-! Reconstruct the actual worker budget and the source loop
    invariant at each newly generated seed, using the phase and
    counter from the first visit to site 72. -/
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

theorem settledAt (wide : 4 ≤ slice) (code : Duration.layout p = true)
    (entry : Duration.clearEntry p = true)
    (first : Reached p level minimum slice worker system v)
    (paid : Signal.Paid p worker j.pool xs)
    (prior : j = Signal.fresh v ∨ AtPoll p j)
    (path : replay p level minimum slice worker system j ks = some (u,n))
    (live : u.pool.tasks.read 1 = some (.live 10 w)) (pc : Again.atPC w = 72) :
    Settled p u := by
  rcases prior with rfl|⟨valid,_,_,_,_,_,_,src,watch⟩
  · exact first ks u n path w live pc
  exact kept ⟨valid,_,_,_,_,_,_,3,src,watch⟩ wide code entry paid path

theorem Visit.memory (wide : 4 ≤ slice) (code : Duration.layout p = true)
    (entry : Duration.clearEntry p = true)
    (first : Reached p level minimum slice worker system v)
    (visit : Visit p level minimum slice worker system v j xs) :
    Signal.Paid p worker j.pool xs ∧
      ((j = Signal.fresh v ∧ xs = []) ∨ (AtPoll p j ∧ xs ≠ [])) := by
  induction visit with
  | start => exact ⟨Signal.initial p worker _,.inl ⟨rfl,rfl⟩⟩
  | answer _ path live pc reply awake ih =>
    have later := ((recorded installed path).paid (rules code entry) ih.1).1
    have stop := settledAt wide code entry first ih.1 (ih.2.imp And.left And.left) path live pc
    exact ⟨Signal.primary system later live _,.inr ⟨resumePoll stop wide live pc reply awake,
      by simp⟩⟩

theorem Visit.restart (wide : 4 ≤ slice) (code : Duration.layout p = true)
    (entry : Duration.clearEntry p = true)
    (first : Reached p level minimum slice worker system v)
    (visit : Visit p level minimum slice worker system v j xs)
    (path : replay p level minimum slice worker system j ks = some (u,n))
    (live : u.pool.tasks.read 1 = some (.live 10 w)) (pc : Again.atPC w = 72)
    (reply : Reply x) :
    ∃ r, Listener.Positive.awake p (time level minimum slice w) w x = some r ∧
      Visit p level minimum slice worker system v (reset u r) (xs ++ ks.map slot ++ [1]) := by
  obtain ⟨paid,prior⟩ := visit.memory wide code entry first
  have stop := settledAt wide code entry first paid (prior.imp And.left And.left) path live pc
  obtain ⟨r,awake,_⟩ := Restart.restart stop wide live pc reply level minimum
  exact ⟨r,awake,.answer visit path live pc reply awake⟩

#print axioms settledAt
#print axioms Visit.memory
#print axioms Visit.restart
end Interrupt.Restart
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
