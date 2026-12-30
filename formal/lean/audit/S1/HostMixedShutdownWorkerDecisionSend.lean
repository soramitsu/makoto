import HostMixedShutdownWorkerDecisionBudget
import HostMixedShutdownWorkerDecisionWords
import HostMixedShutdownSenderComplete

/-! At a positive bounded length the real tape is already one
    read shorter. Run the verified sender with this world and
    restore its result to the worker without replaying the read. -/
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


open Worker (IOState)
def io (w : Start) (x : Int) : IOState emptyObs :=
  ⟨Host.charge (request x).call.op w.data.host.world,HostLive.Machine.tail w.data.host.tape⟩

def sent (w : Start) (x : Int) (body : EchoStart.Body) (inner : EchoHandoff.Inner)
    (t : Store) (world : IOState emptyObs) (count : Nat) (record : Raw.Full.Value) (tick : Nat) :=
  WorkerTurn.install w (Send.returned w.ctrl.saved body inner tick)
    (Send.data w.data.host.calls (EchoFrameCall.restored (store w x t) record count) world)

theorem send [Meaning] (same : ∀ q, Raw.Represents bs q ↔ q = p)
    (verified : EchoSend.verify bs = true) (checked : Send.check p = true)
    (flow : Raw.EchoBudget.Guards.SendLoop.valid p = true)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (layout : Layout p g body sp b x y w)
    (child : Child.Dispatch p g body z b duo x y q w) (depth : 2 < b.depth)
    (read : Read w x y t)
    (choice : EchoFrameCall.Decision t (store w x t) (payload w x) (used w x) (parsedSize w x))
    (fit : typed p g (store w x t) = true)
    (ready : Raw.EchoBudget.Guards.Ready p b (draining (used w x)) (resumed w x body inner t j))
    (ok : ¬(parsedSize w x = 0 ∨ parsedSize w x = EchoBuffer.overflow)) :
    ∃ world count record tick steps,
      Send.Receipt p sender w.data.host.calls x (payload w x) (used w x) (parsedSize w x) 0
        (store w x t) (io w x) world count record ∧
      j+6+1 < tick ∧ tick ≤ b.steps ∧
      Before p g b steps (output w x body inner t j) (sent w x body inner t world count record tick) ∧
      Raw.EchoBudget.Guards.Ready p b (draining (used w x))
        (sent w x body inner t world count record tick) := by
  obtain ⟨pos,inside⟩ := within read choice ok
  have space : 0 < w.data.host.calls.room := by rw [child.space];omega
  have entry : alignedService p g b (Send.cursor w.ctrl.saved body inner (j+6))
      (Send.data w.data.host.calls (store w x t) (io w x)) = true :=
    layout.during fit _ _
  have credit : Send.Credit p b (Send.cursor w.ctrl.saved body inner (j+6)) (draining (used w x)) :=
    (paths point ready).1
  obtain ⟨world,count,record,tick,receipt,low,high,⟨steps,path,rank⟩,paid⟩ :=
    Send.complete same verified checked flow point layout.who space (initial read) choice
      pos inside entry credit
  refine ⟨world,count,record,tick,steps,receipt,low,high,?_,paid⟩
  simp only [output,elapsed,if_neg ok,if_neg (not_or.mp ok).1,if_neg (not_or.mp ok).2]
  refine ⟨path,layout.who.fn,rfl,rfl,fun _ _ => rfl,?_⟩
  exact Nat.le_trans (Nat.le_of_eq (Nat.add_assoc ..).symm) (Nat.add_le_add_right rank 1)

#print axioms send
end Decision
end Scan
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
