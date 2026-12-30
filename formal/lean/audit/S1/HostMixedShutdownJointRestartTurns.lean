import HostMixedShutdownJointRestartLinked

/-! An ordinary worker step has a corresponding step in the
    original replay. A listener step needs no extra worker move.
    This remains true after any number of hypothetical park answers. -/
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

theorem Linked.ready (link : Linked p level minimum slice worker system v j)
    (wide : 4 ≤ slice) (code : Duration.layout p = true)
    (entry : Duration.clearEntry p = true)
    (base : AllReady p level minimum slice worker system (Signal.fresh v)) :
    Signal.Tree.Ready p worker (clock level minimum slice j) system j := by
  obtain ⟨d,old,related,current⟩ := link.replay
  obtain ⟨ks,n,run⟩ := old
  have answer := base ks d n run
  rcases current with rfl|settled
  · exact answer
  have main : Parent p level minimum slice worker system j :=
    parent settled link.id link.active wide
  refine ⟨?_,main.progress⟩
  intro i tag q live
  by_cases same : i = 1
  · subst i; exact main.responds
  obtain ⟨_,paid⟩ := link.paid
  have law : Duration.ListenerRules p worker system := rules code entry
  have prior := ((recorded installed run).paid law (Signal.initial p worker v)).1
  have slot := (related.others i same).symm.trans live
  exact related.symm.answered installed law prior paid.rows same slot
    (answer.1 i tag q slot) _

theorem Linked.turn (link : Linked p level minimum slice worker system v j)
    (wide : 4 ≤ slice) (code : Duration.layout p = true)
    (entry : Duration.clearEntry p = true)
    (hit : Signal.turn p worker system j i yes = some u) :
    Linked p level minimum slice worker system v u := by
  have same := (Signal.ordinary installed hit).1
  obtain ⟨_,paid⟩ := link.paid
  have law : Duration.ListenerRules p worker system := rules code entry
  have go : Signal.step p worker (clock level minimum slice j) system j (.select i yes) =
      some u := hit
  have later := ((Signal.taken installed go).paid law paid).1
  refine ⟨by rw [same,link.id],by rw [same];exact link.active,⟨_,later⟩,?_⟩
  obtain ⟨d,old,related,current⟩ := link.replay
  rcases current with rfl|settled
  · exact ⟨u,old.extend go,.refl _,.inl rfl⟩
  have next : Settled p u := by
    apply settled.kept (now := 0) (k := .select i yes)
      (service := service) (caller := caller) (o := o) (level := level) (minimum := minimum)
      wide code entry paid
    rw [step,ordinary go]; exact go
  by_cases main : i = 1
  · subst i
    have response : Parent p level minimum slice worker system j :=
      parent settled link.id link.active wide
    obtain ⟨w,rfl⟩ := response.continueAt installed hit
    exact ⟨d,old,related.replace w,.inr next⟩
  obtain ⟨_,prior⟩ := old.meters installed law
  obtain ⟨grant,g,back,keep⟩ := related.copyTurn installed paid.rows prior.rows main hit
  exact ⟨g,old.extend (k := .select i grant) back,keep,.inr next⟩

#print axioms Linked.ready
#print axioms Linked.turn
end Interrupt.Restart
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
