import HostMixedShutdownWorkerDecisionRelay
import HostMixedShutdownGuardsContinuation

/-! The decoded remainder of the loop body pays for all length
    decisions. No extra time assumption is needed after the parser. -/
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

theorem credit (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (ready : Raw.EchoBudget.Guards.Ready p b watch (resumed w x body inner t j)) :
    j+7 ≤ b.steps := by
  obtain ⟨_,_,depth,n,m,live,_,paid,_⟩ := ready
  have size := congrArg List.length point.body
  simp only [List.length_map,List.length_take] at size
  change min 9 inner.body.length = 9 at size
  simp only [Raw.erase,resumed,WorkerTurn.install,Positive.pending,Raw.eraseFrame,
    List.map_cons,Raw.eraseCont,Raw.machine] at live paid
  cases live with
  | block code tail =>
    obtain ⟨cost,_,inside⟩ := Raw.EchoBudget.Guards.suffix code (by rw [List.length_drop];omega :
      7 ≤ (inner.body.drop 2).length)
    omega

theorem typedStore (small : Copied p g w x t) (larger : Compared p g w x t) :
    typed p g (store w x t) = true := by
  unfold store last
  split
  · exact small.short
  split
  · exact larger.typedStop
  exact larger.typedRecord

theorem exit (check : locals p = true) (normal : acceptsRecord p = true)
    (h : Layout p g body sp b x y w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (read : Read w x y t) (valid : typed p g (workerStore w x t) = true)
    (ready : Raw.EchoBudget.Guards.Ready p b watch (resumed w x body inner t j)) :
    Before p g b (positions (parsedSize w x)) (resumed w x body inner t j)
      (output w x body inner t j) ∧
    EchoFrameCall.Decision t (store w x t) (payload w x) (used w x) (parsedSize w x) ∧
    typed p g (store w x t) = true := by
  have a := copied h check read valid
  have c := compared h point check normal a
  exact ⟨relay h point valid a c (credit point ready),choice read a c,typedStore a c⟩

#print axioms credit
#print axioms typedStore
#print axioms exit
end Decision
end Scan
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
