import HostMixedShutdownWorkerRoundRepeat

/-! Recover the next loop budget from the actual shared callback cost.
    Include the final iteration, where the guard will be false. -/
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

theorem callback (ops : Exit.Code p body)
    (code : Raw.EchoBudget.Code p 7 (body.loop.body.drop 16) n index) : 27 ≤ n := by
  obtain ⟨a,hit⟩ := ops.lock
  rw [atPC hit] at code
  have program := ops.program
  simp only [EchoLock.program,Bool.and_eq_true,Option.any_eq_true] at program
  obtain ⟨⟨_,f,slot,ok⟩,_⟩ := program
  have bound : ∃ xs, f.body = some xs := by
    cases idx : f.body with
    | none => simp [EchoLock.closure,idx,EchoLock.callbackBody] at ok
    | some xs => exact ⟨_,rfl⟩
  obtain ⟨xs,fn⟩ := bound
  cases code with
  | cons head _ =>
    have test := head {}
    simp only [Raw.plan,EchoLock.kind,Raw.invoke,slot,fn,Bool.false_eq_true,ite_false] at test
    cases test with
    | call _ _ =>
      simp only [callCost,ite_true]
      omega

theorem budget (ops : Exit.Code p body)
    (bundle : EchoClose.Bundle p g loc body.code counter)
    (ready : Raw.EchoBudget.Guards.Ready p b (roundWatch n) (Exit.locked w x body t tick)) :
    Raw.EchoBudget.Guards.Ready p b (roundWatch n) (Exit.nextRound w x body t tick) ∧ tick+54 ≤ b.steps := by
  obtain ⟨⟨here,callers⟩,bound,depth,i,m,live,kept,paid,room⟩ := ready
  simp only [Raw.erase,Exit.locked,WorkerTurn.install,cursor,EchoStart.Body.inside,
    Raw.eraseFrame,List.map_cons,Raw.eraseCont,Raw.machine] at live paid
  cases live with
  | block part tail =>
    have low := callback ops part
    cases tail with
    | @loop _ _ _ k h z _ _ _ head inside rest =>
      have budget : Raw.EchoBudget.Guards.Ready p b (roundWatch n) (Exit.nextRound w x body t tick) := by
        refine ⟨⟨_,callers⟩,bound,depth,_,m,.loop head inside rest,kept,?_,room⟩
        simp only [Exit.nextRound,WorkerTurn.install,Raw.erase,cursor,phaseCost] at paid ⊢
        omega
      refine ⟨budget,?_⟩
      obtain ⟨_,_,site⟩ := ops.branch
      obtain ⟨len,_⟩ := List.getElem?_eq_some_iff.mp site
      change Raw.EchoBudget.Code p 7 body.loop.body z depth at inside
      obtain ⟨_,_,full⟩ := Raw.EchoBudget.Guards.suffix inside (by omega : 18 ≤ body.loop.body.length)
      have leg : 1 ≤ h := by
        change Raw.EchoBudget.Code p 7 [_] h depth at head
        cases head
        omega
      cases rest with
      | block code _ =>
        change Raw.EchoBudget.Code p 7 (body.code.drop 4) _ depth at code
        rw [bundle.suffixAt] at code
        obtain ⟨_,_,closing⟩ := Raw.EchoBudget.Guards.suffix code (by change 9 ≤ 9;decide : 9 ≤ (EchoClose.suffix loc).length)
        simp only [phaseCost,Raw.EchoBudget.top] at paid
        omega

#print axioms callback
#print axioms budget
end Rounds
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
