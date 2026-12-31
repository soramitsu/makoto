import HostMixedShutdownGuardsCredit
import HostMixedShutdownWorkerScannerControl

/-! Split the reservation of the drain body at its actual loan
    and call statements. The depth and code come from the callee
    looked up by Core, including its own charged stack. -/
namespace Makoto.S1.Raw.EchoBudget.Guards
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Budget} {a : Advice}
    {i n k h j : Nat} {t : Tokens} {s : Watch} {op : Op}
    {c : Config Window} {cs : List Advice}
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
open Raw.Full Raw.Full.Goal

variable {m u v : Mem} {d : Config Window} {r : Watch}
variable {q z w : Mutex.Start} {g frame sender : Func} {decl : Out}
    {x y : Int} {body : EchoStart.Body} {sp : Span}
    {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {store : Full.Store}
open Continuous.Duration.SharedEntry.Walk
variable {code : Block} {depth size : Nat}

theorem atPC {xs : Block} {stmt : Stmt} (hit : xs[i]? = some stmt) :
    xs.drop i = stmt :: xs.drop (i+1) := by
  obtain ⟨pos,eq⟩ := List.getElem?_eq_some_iff.mp hit
  rw [List.drop_eq_getElem_cons pos,eq]

theorem callee (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (fn : frame.body = some code) (inside : Code p 7 inner.body size depth) :
    ∃ e n m, depth = e+1 ∧ Code p 20 code n e ∧
      Code p 7 (inner.body.drop 2) m (e+1) ∧ 2+n+m ≤ size := by
  obtain ⟨_,check⟩ := Scan.indexed (j := 24) (kind := EchoFrameCall.checkOp) point
    (by decide : 0 < 9) rfl
  obtain ⟨_,call⟩ := Scan.indexed (j := 25) (kind := EchoFrameCall.frameOp) point
    (by decide : 1 < 9) rfl
  change Code p 7 (inner.body.drop 0) size depth at inside
  rw [atPC check,atPC call] at inside
  cases inside with
  | cons _ after =>
    cases after with
    | @cons _ _ _ _ size _ invoke rest =>
      have next : Fits p 7 (.call 20 false false code) size depth := by
        simpa only [Raw.plan,EchoFrameCall.frameOp,Raw.invoke,Bool.false_eq_true,if_false,
          point.call.access.frameFn,fn] using invoke {}
      cases next with
      | call parser _ =>
        refine ⟨_,_,_,rfl,parser,rest,?_⟩
        simp only [callCost,Bool.false_eq_true,ite_false]
        omega

#print axioms atPC
#print axioms callee
end Makoto.S1.Raw.EchoBudget.Guards
