import HostMixedShutdownWorkerDecisionGrants
import HostMixedShutdownWorkerExitEvaluate

/-! Keep the credit for the remaining body on a send. A break
    removes exactly one loop token. The first outer sample pays
    for the lock callback and close even when the parser runs long. -/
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


namespace Scan
open EchoFrameCall (headState awaitFrame checkOp frameOp)
open EchoStart (cursor)
variable {code : Raw.Block}

variable {bs : List UInt8}

namespace Decision
open EchoFrameCall (Clear small long)
open EchoReceive (put putOther)

open Raw.EchoBudget Raw.EchoBudget.Guards

variable {j : Nat} {watch : Watch}

theorem paths (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (ready : Raw.EchoBudget.Guards.Ready p b (draining (used w x)) (resumed w x body inner t j)) :
    Raw.EchoBudget.Guards.Ready p b (draining (used w x))
      (WorkerTurn.install w (cursor w.ctrl.saved (j+6) (waiting body inner 8))
        (after w x (store w x t))) ∧
    ∀ tick, tick ≤ j+7 →
      Raw.EchoBudget.Guards.Ready p b Raw.EchoBudget.Guards.first
        (Exit.locked w x body (store w x t) tick) := by
  obtain ⟨⟨here,callers⟩,bound,depth,n,m,live,kept,paid,room⟩ := ready
  have size := congrArg List.length point.body
  simp only [List.length_map,List.length_take] at size
  change min 9 inner.body.length = 9 at size
  simp only [Raw.erase,resumed,WorkerTurn.install,Positive.pending,Raw.eraseFrame,
    List.map_cons,Raw.eraseCont,Raw.machine] at live paid
  cases live with
  | block code tail =>
    obtain ⟨cost,rest,low⟩ := Raw.EchoBudget.Guards.suffix code (by
      rw [List.length_drop];omega : 6 ≤ (inner.body.drop 2).length)
    rw [List.drop_drop] at rest
    constructor
    · exact ⟨⟨here,callers⟩,bound,depth,_,m,.block rest tail,kept,by
        simp only [WorkerTurn.install,Raw.erase,cursor]
        omega,room⟩
    intro tick le
    change Stack p 7 depth _ here _ at tail
    cases tail with
    | @loop _ ns _ _ _ _ _ _ _ _ _ outer =>
      refine ⟨⟨ns,callers⟩,⟨bound.loops.tail,bound.stack⟩,
        depth,_,m,outer,kept,?_,room⟩
      · simp only [Exit.locked,WorkerTurn.install,Raw.erase,cursor]
        simp only [phaseCost,Raw.EchoBudget.top] at paid
        omega

theorem lockTime {a : Store} {tick : Nat}
    (ready : Raw.EchoBudget.Guards.Ready p b Raw.EchoBudget.Guards.first
      (Exit.locked w x body a tick)) :
    tick + 999999 ≤ b.steps := by
  obtain ⟨⟨here,callers⟩,bound,depth,n,m,live,_,paid,_⟩ := ready
  simp only [Raw.erase,Exit.locked,WorkerTurn.install,cursor,EchoStart.Body.inside,
    Raw.eraseFrame,List.map_cons,Raw.eraseCont,Raw.machine] at live paid
  cases live with
  | block _ tail =>
    cases tail with
    | @loop _ _ _ k h z _ _ _ _ _ _ =>
      have seen := bound.loops
      change Rows [.seen (.receive 0)] (k::_) at seen
      cases seen with
      | cons enough _ =>
        change 999999 ≤ k at enough
        have cost : k ≤ (k+1)*(1+h+z) := by
          have le := Nat.mul_le_mul_left (k+1) (show 1 ≤ 1+h+z by omega)
          omega
        simp only [phaseCost,Raw.EchoBudget.cost] at paid
        omega

#print axioms paths
#print axioms lockTime
end Decision
end Scan
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
