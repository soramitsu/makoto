import HostMixedShutdownJointRestartTurns

/-! Derive the invariant of the actual task driver using a single
    cooperative prefix proof. The proof does not require repeating
    that proof for hypothetical host replies. -/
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

theorem Linked.post (link : Linked p level minimum slice worker system v j)
    (wide : 4 ≤ slice) (code : Duration.layout p = true)
    (entry : Duration.clearEntry p = true)
    (hit : Signal.notify p worker system j i = some u) :
    Linked p level minimum slice worker system v u := by
  obtain ⟨_,paid⟩ := link.paid
  have law : Duration.ListenerRules p worker system := rules code entry
  have go : Signal.step p worker (clock level minimum slice j) system j (.signal i) = some u := hit
  have later := ((Signal.taken installed go).paid law paid).1
  have awake := (Signal.signalled hit).wake
  obtain ⟨on,free,no⟩ := link.active
  have status : u.main = {j.main with permit := true} := by
    simp [awake,Cooperative.unpark,on,no]
  refine ⟨?_,?_,⟨_,later⟩,?_⟩
  · rw [status]; exact link.id
  · rw [status]; exact ⟨on,free,no⟩
  obtain ⟨d,old,related,current⟩ := link.replay
  rcases current with rfl|settled
  · exact ⟨u,old.extend go,.refl _,.inl rfl⟩
  obtain ⟨g,notify,keep⟩ := related.copyPost hit
  refine ⟨g,old.extend (k := .signal i) notify,keep,.inr ?_⟩
  exact settled.kept (now := 0) (k := .signal i)
    (service := service) (caller := caller) (o := o) (level := level) (minimum := minimum)
    wide code entry paid hit

theorem closed (wide : 4 ≤ slice) (code : Duration.layout p = true)
    (entry : Duration.clearEntry p = true)
    (first : Reached p level minimum slice worker system v)
    (base : AllReady p level minimum slice worker system (Signal.fresh v)) :
    Closed p level minimum slice worker system (Linked p level minimum slice worker system v) := by
  refine ⟨fun _ h => h.active,fun _ h => h.paid,fun _ h => h.ready wide code entry base,
    fun _ h _ _ _ hit => h.turn wide code entry hit,
    fun _ h _ _ hit => h.post wide code entry hit,?_⟩
  intro j link w live pc x reply
  obtain ⟨r,awake,kept⟩ := link.restart first live pc wide reply
  exact ⟨r,j.main,awake,kept⟩

theorem safety (wide : 4 ≤ slice) (code : Duration.layout p = true)
    (entry : Duration.clearEntry p = true)
    (first : Reached p level minimum slice worker system v)
    (base : AllReady p level minimum slice worker system (Signal.fresh v)) :
    Offset.Alone.Safe (driver p level minimum slice worker system) (Tasks.initial 10 v) :=
  (closed wide code entry first base).safety installed (rules code entry) (initial v)

#print axioms Linked.post
#print axioms closed
#print axioms safety
end Interrupt.Restart
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
