import HostMixedShutdownWorkerDecisionChoice

/-! Connect the three exact parser outcomes to the worker search.
    The early exits go to the mutex, all other lengths to send_all. -/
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

variable {j : Nat}

def positions (k : Nat) := if k = 0 then 4 else 8
def elapsed (k : Nat) := if k = 0 then 4 else if k = EchoBuffer.overflow then 7 else 6

def output (w : Start) (x : Int) (body : EchoStart.Body) (inner : EchoHandoff.Inner)
    (t : Store) (j : Nat) :=
  let k := parsedSize w x
  let atEnd := if k = 0 ∨ k = EchoBuffer.overflow then body.inside 16 else waiting body inner 8
  WorkerTurn.install w (cursor w.ctrl.saved (j+elapsed k) atEnd) (after w x (store w x t))

theorem relay (h : Layout p g body sp b x y w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (ok : typed p g (workerStore w x t) = true)
    (a : Copied p g w x t) (c : Compared p g w x t)
    (room : j+7 ≤ b.steps) :
    Before p g b (positions (parsedSize w x)) (resumed w x body inner t j)
      (output w x body inner t j) := by
  have front := (compare h point ok a (by omega : j+2 ≤ b.steps)).chain
    (short h point a (by omega : j+4 ≤ b.steps))
  refine ⟨?_,point.worker.receive.worker,rfl,rfl,fun _ _ => rfl,?_⟩
  · by_cases zero : parsedSize w x = 0
    · simp only [next,if_pos zero] at front
      simp only [output,positions,elapsed,store,if_pos zero,if_pos (Or.inl zero :
        parsedSize w x = 0 ∨ parsedSize w x = EchoBuffer.overflow)]
      exact front
    simp only [next,if_neg zero] at front
    have endAt := wide h point a c (by omega : j+3+4 ≤ b.steps)
    have route := front.chain endAt
    by_cases over : parsedSize w x = EchoBuffer.overflow
    · simp only [destination,if_pos over] at route
      simp only [output,positions,elapsed,store,if_neg zero,if_pos over,
        if_pos (Or.inr over : parsedSize w x = 0 ∨ parsedSize w x = EchoBuffer.overflow)]
      exact route
    simp only [destination,if_neg over] at route
    simp only [output,positions,elapsed,store,if_neg zero,if_neg over,
      if_neg (not_or.mpr ⟨zero,over⟩)]
    exact route
  by_cases zero : parsedSize w x = 0
  · simp only [output,positions,elapsed,if_pos zero,if_pos (Or.inl zero :
        parsedSize w x = 0 ∨ parsedSize w x = EchoBuffer.overflow)]
    change 4 + (10 * (b.steps-(j+4)) + (9 + (w.ctrl.saved.map Raw.bill).sum) + 1) ≤
      10 * (b.steps-j) + (15 + (w.ctrl.saved.map Raw.bill).sum) + 1
    omega
  by_cases over : parsedSize w x = EchoBuffer.overflow
  · simp only [output,positions,elapsed,if_neg zero,if_pos over,if_pos (Or.inr over :
        parsedSize w x = 0 ∨ parsedSize w x = EchoBuffer.overflow)]
    change 8 + (10 * (b.steps-(j+7)) + (9 + (w.ctrl.saved.map Raw.bill).sum) + 1) ≤
      10 * (b.steps-j) + (15 + (w.ctrl.saved.map Raw.bill).sum) + 1
    omega
  simp only [output,positions,elapsed,if_neg zero,if_neg over,if_neg (not_or.mpr ⟨zero,over⟩)]
  change 8 + (10 * (b.steps-(j+6)) + (15 + (w.ctrl.saved.map Raw.bill).sum) + 1) ≤
    10 * (b.steps-j) + (15 + (w.ctrl.saved.map Raw.bill).sum) + 1
  omega

#print axioms relay
end Decision
end Scan
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
