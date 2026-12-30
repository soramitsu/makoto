import HostMixedShutdownWorkerDecisionGrants
import HostMixedShutdownWorkerExitEvaluate

/-! Reuse the values received at the socket to capture the two
    U64 words at the lock and bound the first send request. -/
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

theorem initial (read : Read w x y t) :
    EchoFrameCall.Start t x (payload w x) (used w x) 0 := by
  simpa only [Nat.zero_add,used,payload] using read.start

theorem words (read : Read w x y t)
    (choice : EchoFrameCall.Decision t (store w x t) (payload w x) (used w x) (parsedSize w x)) :
    Exit.Counts (store w x t) (used w x) 0 := by
  have start := initial read
  have size := start.bound
  refine ⟨(choice.keepOld 16 (by decide)).trans read.got,
    (choice.keepOld 17 (by decide)).trans start.previous,?_,by decide⟩
  apply (Raw.Full.rangeEq ..).mpr
  change 0 ≤ (used w x : Int) ∧ (used w x : Int) < 2^64
  omega

theorem within (read : Read w x y t)
    (choice : EchoFrameCall.Decision t (store w x t) (payload w x) (used w x) (parsedSize w x))
    (ok : ¬(parsedSize w x = 0 ∨ parsedSize w x = EchoBuffer.overflow)) :
    0 < parsedSize w x ∧ parsedSize w x ≤ used w x := by
  have first := choice.exactLength
  rcases (initial read).ready.cases with ⟨zero,_⟩|⟨bad,_⟩|⟨_,bound,_⟩
  · exact False.elim (ok (.inl (first.trans zero)))
  · exact False.elim (ok (.inr (first.trans bad)))
  exact ⟨Nat.pos_of_ne_zero (not_or.mp ok).1,first ▸ bound⟩

#print axioms initial
#print axioms words
#print axioms within
end Decision
end Scan
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
