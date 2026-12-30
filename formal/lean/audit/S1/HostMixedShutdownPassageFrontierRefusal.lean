import HostMixedShutdownPassageFrontierPublished

/-! Startup refusals return status two. They do not meet
    the zero-return readiness predicate. Prove task safety
    directly for the driver that accepts both park replies. -/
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
open Publication (reader model idle)

local notation "adjusted" => Interrupt.driver p level minimum slice worker m

theorem unchanged (away : Again.atPC v ≠ 72)
    (ok : m.dispatch v ≠ .fault .invalid) :
    (adjusted).dispatch v = m.dispatch v := by
  have clear : Listener.Positive.park p (time level minimum slice v) v = none := by
    cases hit : Listener.Positive.park p (time level minimum slice v) v with
    | none => rfl
    | some c => exact (away (Interrupt.selected hit).2.1).elim
  simp only [Interrupt.driver,Interrupt.action,clear,Option.isSome_none,Bool.false_eq_true,if_false]
  rcases Signal.checked p worker m v with same|⟨bad,_⟩
  · exact same
  exact (ok bad).elim

theorem chainSafety (origin : Signal.Origins p worker m)
    (path : Publication.Chain p worker m s n t) :
    Offset.Alone.Safe adjusted (.running s) ↔ Offset.Alone.Safe adjusted (.running t) := by
  induction path with
  | done => exact Iff.rfl
  | @more s u t n head tail ih =>
    obtain ⟨v,one,away,go⟩ := head
    have run := Signal.selected origin (go false)
    have ok : m.dispatch v ≠ .fault .invalid := by
      intro bad
      rw [bad] at run
      cases run
    rw [one.enabled,unchanged away ok]
    refine Iff.trans (Offset.Alone.single (Growth.transfer (m := m) rfl run) ?_) ih
    intro z fire
    have orig := Growth.transfer (m := adjusted) (k := m) rfl fire
    cases z with
    | fault => exact (Signal.Tree.exclusive (s := idle s) origin run orig).elim
    | exit =>
      generalize eq : m.dispatch v = act at orig run
      cases orig with
      | exit main =>
        cases run with
        | finish other => exact (other main).elim
    | running q =>
      obtain ⟨grant,found⟩ := Listener.Segments.recover origin orig
      exact congrArg _ (Option.some.inj (found.symm.trans (go grant)))

theorem refusedSafety (origin : Signal.Origins p worker m)
    (denied : Publication.Refused p worker m s n) : Offset.Alone.Safe adjusted (.running s) := by
  obtain ⟨t,path,endAt⟩ := denied
  obtain ⟨v,one,away,reply⟩ := endAt.returns
  have ok : m.dispatch v ≠ .fault .invalid := by rw [reply]; simp
  rw [chainSafety origin path,one.enabled,unchanged away ok,reply]
  refine (Offset.Alone.single (.exit rfl) ?_).mpr exitSafe
  intro z fire
  cases fire with
  | exit => rfl
  | finish other => exact (other rfl).elim

#print axioms unchanged
#print axioms chainSafety
#print axioms refusedSafety
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
