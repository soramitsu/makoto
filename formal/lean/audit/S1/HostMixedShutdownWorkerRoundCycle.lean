import HostMixedShutdownWorkerRoundTime

/-! A successful read advances the sampled rank and pays for
    re-entry into the drain loop at the new host clock. -/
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
open Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint.Workers (roundWatch)

theorem cycle {a : Store} {next : Start}
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (ready : Raw.EchoBudget.Guards.Ready p b (roundWatch n) (Exit.nextRound w x body t tick))
    (positive : 0 < n) (more : n < 1000000)
    (saved : next.ctrl.saved = w.ctrl.saved) :
    Raw.EchoBudget.Guards.Ready p b (roundWatch (n+1))
      (WorkerTurn.install next (cursor next.ctrl.saved (tick+42) (body.inside 15))
        (after next x a)) := by
  obtain ⟨⟨here,callers⟩,bound,depth,i,m,live,kept,paid,room⟩ := ready
  simp only [Raw.erase,Exit.nextRound,WorkerTurn.install,cursor,EchoStart.Body.top,
    Raw.eraseFrame,List.map_cons,Raw.eraseCont,Raw.machine] at live paid
  cases live with
  | @loop _ _ _ k h z _ _ _ head inside rest =>
    have seen := bound.loops
    change Rows [.seen (.receive (n-1))] (k::_) at seen
    cases seen with
    | cons enough left =>
      change 1000000 - (n-1) - 1 ≤ k at enough
      have took : 1 ≤ k := by omega
      have remaining : 1000000 - n - 1 ≤ k-1 := by omega
      have high : 1 ≤ h := by
        change Raw.EchoBudget.Code p 7 [_] h depth at head
        cases head
        omega
      obtain ⟨_,site⟩ := point.loop
      have hit : body.loop.body[15]? = some _ := site
      obtain ⟨len,_⟩ := List.getElem?_eq_some_iff.mp hit
      change Raw.EchoBudget.Code p 7 body.loop.body z depth at inside
      obtain ⟨j,part,low⟩ := Raw.EchoBudget.Guards.suffix inside
        (by omega : 15 ≤ body.loop.body.length)
      have charge : cost k h z = cost (k-1) h z + (1+h+z) := by
        have step := oneMore (k := k-1) (n := h) (m := z)
        rwa [Nat.sub_add_cancel took] at step
      simp only [WorkerTurn.install,cursor,saved]
      refine ⟨⟨(k-1)::_,callers⟩,⟨.cons remaining left,bound.stack⟩,depth,_,m,
        .block part (.loop head inside rest),kept,?_,room⟩
      simp only [Raw.erase,phaseCost] at paid ⊢
      omega

#print axioms cycle
end Rounds
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
