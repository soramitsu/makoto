import HostMixedShutdownWorkerRoundContinue

/-! The prepaid drain body provides the first sample and
    leaves every enclosing receive token untouched. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

namespace Walk
variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}
    {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {c d e : Config} {m u v : Mem} {n r : Nat}


namespace Rounds
open EchoStart (cursor)
variable {tick index : Nat} {bs : Host.Bytes}
open EchoReceive (put putOther)
open Finish (Reserved)


open Raw.EchoBudget Raw.EchoBudget.Guards
open Scan (scanLoop waiting)
open Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint.Workers (roundWatch)
variable {s : Store} {len : Nat}

def sampleAt (w : Start) (x : Int) (body : EchoStart.Body) (s : Store) (tick : Nat) :=
  WorkerTurn.install w (cursor w.ctrl.saved tick (body.inside 15)) (after w x s)

def atDrain (w : Start) (x : Int) (body : EchoStart.Body) (inner : EchoHandoff.Inner)
    (s : Store) (len tick : Nat) :=
  WorkerTurn.install w (cursor w.ctrl.saved (tick+3) (waiting body inner 0))
    (after w x (EchoFrameCall.headState s len))

theorem innerReady (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (bound : len ≤ 4096)
    (paid : Raw.EchoBudget.Guards.Ready p b (roundWatch n) (sampleAt w x body s tick)) :
    tick+4 ≤ b.steps ∧ Raw.EchoBudget.Guards.Ready p b
      ⟨[.seen (.drain len),.seen (.receive (n-1))],[[]]⟩
      (atDrain w x body inner s len tick) := by
  obtain ⟨tokens,valid,depth,size,carry,stack,prev,costs,space⟩ := paid
  obtain ⟨span,here⟩ := point.loop
  have hit : body.loop.body[15]? = some ⟨inner.kind,22,span⟩ := here
  change Stack p 7 depth (.block (body.loop.body.drop 15)::
    (body.inside 16).tail.map (Raw.eraseCont Raw.machine)) tokens.here size at stack
  rw [atPC hit] at stack
  change tick + size + carry ≤ b.steps at costs
  cases stack with
  | @block _ _ _ _ outside part remaining =>
    cases part with
    | @cons _ _ _ _ _ tail action rest =>
      have loop := action {}
      change Fits p 7 (.loop (scanLoop inner)) _ _ at loop
      cases loop with
      | @loop _ _ head total k _ test first inside =>
        have eq : k = 4096 := (Option.some.inj (show some 4096 = some k from test)).symm
        subst k
        have high : 1 ≤ head := by
          change Raw.EchoBudget.Code p 7 [_] head depth at first
          cases first
          omega
        have reserve : 1 ≤ Raw.EchoBudget.cost 4095 head total := by
          rw [Raw.EchoBudget.top]
          omega
        have charge : cost 4096 head total = cost 4095 head total + (1+head+total) := oneMore
        have rem : (Previous.seen (.drain len)).remaining ≤ 4095 := by
          change len - 1 ≤ 4095
          omega
        refine ⟨by omega,⟨4095::tokens.here,tokens.callers⟩,⟨.cons rem valid.loops,valid.stack⟩,
          depth,total + (cost 4095 head total + (tail + outside)),carry,
          .block inside (.loop first inside (.block rest remaining)),prev,?_,space⟩
        change tick + 3 + _ + carry ≤ b.steps
        omega

#print axioms innerReady
end Rounds
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
