import HostMixedShutdownPassageBalanceDrain

/-! Track the number of allocated or charged accepts along the
    actual listener prefix. A refused launch does not advance
    this number until its atomic increment. Only positive caps
    require accounting, so an uncapped count can saturate. -/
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

structure Offer (p : Schema.Program) (worker : Raw.Budget) (slice cap total : Nat)
    (v : Mutex.Start) (body : Raw.Block) (l : Raw.Loop) (f : Func) (fd status : Int) : Prop where
  src : Source p f body l worker slice
  fork : WaitingFork p f body l fd cap total v status
  spare : Spare v
  late : 38 ≤ v.ctrl.ticks

inductive Path (p : Schema.Program) (worker : Raw.Budget) (slice : Nat)
    (m : Mutex.Machine) (cap : Nat) : Nat → Mutex.Start → Nat → Prop where
  | cutoff {total : Nat} {v : Mutex.Start} (early : Again.atPC v < 68) :
      Path p worker slice m cap total v 0
  | drain {f : Func} {body : Raw.Block} {sp : Shutdown.Spans} {fd : Int}
      {total n : Nat} {v : Mutex.Start} (layout : Shutdown.Layout p f body sp)
      (ready : Shutdown.Ready p f body sp v fd cap total) (late : 38 ≤ v.ctrl.ticks) :
      Path p worker slice m cap total v n
  | localStep {total n : Nat} {v w : Mutex.Start}
      (early : Again.atPC v < 68) (next : m.dispatch v = .next w)
      (later : Path p worker slice m cap total w n) : Path p worker slice m cap total v (n+1)
  | launch {total last n : Nat} {v child : Mutex.Start}
      {body : Raw.Block} {l : Raw.Loop} {f : Func} {fd status : Int}
      (early : Again.atPC v < 68) (offer : Offer p worker slice cap last v body l f fd status)
      (start : m.dispatch v = .spawn 14 child (Mutex.Accept.back (offeredAt v body l)))
      (growth : 0 < cap → last = total+1)
      (resume : ∀ id : Post.Task, Path p worker slice m cap (if id.isSome then last else total)
        (Mutex.Accept.back (offeredAt v body l) id) n) :
      Path p worker slice m cap total v (n+1)
  | add {total last n : Nat} {v : Mutex.Start} {d : Again.Increment}
      (early : Again.atPC v < 68)
      (charge : m.dispatch v = .atomic 2 3 (EchoCounter.op .failed d.resume))
      (growth : 0 < cap → last = total+1)
      (resume : ∀ x, Raw.Data.inRange .U64 x = true →
        Path p worker slice m cap last (d.resume 42 (EchoCounter.word x)) n) :
      Path p worker slice m cap total v (n+1)

theorem Path.shrink {r : Nat} (h : Path p worker slice m cap total v n) (le : r ≤ n) :
    Path p worker slice m cap total v r := by
  induction h generalizing r with
  | cutoff off => rw [Nat.eq_zero_of_le_zero le]; exact .cutoff off
  | drain src ready late => exact .drain src ready late
  | localStep off next _ ih =>
    cases r with
    | zero => exact .cutoff off
    | succ => exact .localStep off next (ih (by omega))
  | launch off offer start growth _ ih =>
    cases r with
    | zero => exact .cutoff off
    | succ => exact .launch off offer start growth (fun id => ih id (by omega))
  | add off charge growth _ ih =>
    cases r with
    | zero => exact .cutoff off
    | succ => exact .add off charge growth (fun x ok => ih x ok (by omega))

#print axioms Path.shrink
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
