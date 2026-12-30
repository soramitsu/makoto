import HostMixedShutdownPassageBalanceTurn

/-! At a granted launch register exactly the worker in the
    newly allocated slot. At a refused launch neither the
    pending list nor the accounted count changes. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage.Frontier
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

namespace ListenerSteps
variable {b : Raw.Budget} {i tag now : Nat} {sp : Shutdown.Spans}
    {s t : Mutex.Table} {yes : Bool}

variable {act : Mutex.Act} {q : Mutex.Start} {x : Int}

namespace Balance
open Publication (reader model idle readSetup)
variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x₀ : Second emptyObs}
    {plan : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}
    {bs : List UInt8} {due : List Nat} {count : Nat} {flag : Bool}

theorem spawn {status : Int} {last : Nat}
    (live : j.pool.tasks.read 1 = some (.live 10 v))
    (accounts : 0 < cap → Account m j.pool total)
    (early : Again.atPC v < 68) (offer : Offer p worker slice cap last v body l f fd status)
    (start : m.dispatch v = .spawn 14 child (Mutex.Accept.back (offeredAt v body l)))
    (growth : 0 < cap → last = total+1)
    (resume : ∀ id : Post.Task, Path p worker slice m cap (if id.isSome then last else total)
      (Mutex.Accept.back (offeredAt v body l) id) n)
    (law : Duration.ListenerRules p worker m) (paid : Signal.Paid p worker j.pool xs)
    (ev : Signal.Event p worker b m j k u) (main : Signal.slot k = 1)
    (forks : Forks p worker slice m j u) :
    Point p worker slice m u n ∧ Workers.Birth p worker m j u := by
  have fire := parentTurn live ev main (by omega)
  have charged := (ev.paid law paid).1
  rw [start] at fire
  obtain ⟨pool,state⟩ := u
  cases fire with
  | spawnNo =>
    exact ⟨.running rfl (resume none) (fun pos => (accounts pos).resume _),
      noBirth m charged (Nat.le_refl _)⟩
  | spawnYes =>
    have low : 1 < j.pool.tasks.next := paid.rows.cursor
    have report := forks _ _ _ _ _ _ _ _ offer live child start
      (by simp [Tasks.Pool.resume,Tasks.Table.put,Tasks.Table.push])
    refine ⟨.running ?_ (resume (some j.pool.tasks.next)) ?_,?_⟩
    · simp [Tasks.Pool.resume,Tasks.Table.put,Tasks.Table.push,Nat.ne_of_lt low]
    · intro pos
      have updated := (accounts pos).spawn paid (report.2 pos)
        (Mutex.Accept.back (offeredAt v body l) (some j.pool.tasks.next))
      rw [← growth pos] at updated
      exact updated
    intro parent parentAt c _ _ slot
    simp [Tasks.Pool.resume,Tasks.Table.put,Tasks.Table.push] at slot
    cases slot
    exact report.1

#print axioms spawn
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
