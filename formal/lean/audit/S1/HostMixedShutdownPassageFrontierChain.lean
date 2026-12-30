import HostMixedShutdownPassageFrontierEntry
import HostMixedShutdownJointRestartRuntime

/-! A startup turn either keeps the only listener away from
    the park site, or ends at the status-two return. Neither
    path requires any assumption about the worker schedule. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage.Frontier
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
open Interrupt.Restart (First Front Reached)
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}

variable {s t : Mutex.Table}
open Publication (reader listener model idle granted)

theorem prepend (chain : Publication.Chain p worker m s n t)
    (origin : Signal.Origins p worker m)
    (suffix : SafeParks p level minimum slice worker m (idle t)) :
    SafeParks p level minimum slice worker m (idle s) := by
  induction chain with
  | done => exact suffix
  | more head tail ih =>
    intro ks u added hit w live pc
    cases ks with
    | nil =>
      cases hit
      obtain ⟨v,one,away,_⟩ := head
      cases Option.some.inj (one.1.symm.trans live)
      exact (away pc).elim
    | cons pair ks =>
      obtain ⟨now,k⟩ := pair
      simp only [Joint.replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
        Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
      obtain ⟨v,first,_,cost,last,rfl,rfl⟩ := hit
      obtain ⟨_,same,rfl,_⟩ := head.only origin first
      cases same
      exact ih suffix _ _ _ last w live pc

theorem refused (denied : Publication.Refused p worker m s n)
    (origin : Signal.Origins p worker m) :
    SafeParks p level minimum slice worker m (idle s) := by
  obtain ⟨t,path,endAt⟩ := denied
  apply prepend path origin
  intro ks u added hit w live pc
  cases ks with
  | nil =>
    cases hit
    obtain ⟨v,one,away,_⟩ := endAt.returns
    cases Option.some.inj (one.1.symm.trans live)
    exact (away pc).elim
  | cons pair ks =>
    obtain ⟨now,k⟩ := pair
    rw [Joint.replay] at hit
    obtain ⟨_,first,_⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,bad,_⟩ := endAt.stop.only origin first
    contradiction

theorem atStart (prefixes : SafeParks p level minimum slice worker m (Signal.fresh v))
    (origin : Signal.Origins p worker m) : First p worker m v := by
  intro j front w live pc
  obtain ⟨⟨ks,n,run⟩,_⟩ := front.original (level := level) (minimum := minimum)
    (slice := slice) origin
  exact prefixes _ _ _ run w live pc

#print axioms prepend
#print axioms refused
#print axioms atStart
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
