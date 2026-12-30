import HostMixedShutdownWorkerDecisionWide

/-! Follow both outcomes of the length sentinel. The zero-cost
    pop of the empty arm does not advance the worker clock. -/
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

def last (w : Start) (x : Int) (t : Store) :=
  if parsedSize w x = EchoBuffer.overflow then halt w x t else progress w x t

def destination (body : EchoStart.Body) (inner : EchoHandoff.Inner) (k : Nat) :=
  if k = EchoBuffer.overflow then body.inside 16 else waiting body inner 8

theorem wide (h : Layout p g body sp b x y w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (shorter : Copied p g w x t) (out : Compared p g w x t)
    (room : j+4 ≤ b.steps) :
    Segment p g b 4 (cursor w.ctrl.saved j (waiting body inner 5)) (after w x (first w x t))
      (cursor w.ctrl.saved (j + if parsedSize w x = EchoBuffer.overflow then 4 else 3)
        (destination body inner (parsedSize w x))) (after w x (last w x t)) := by
  obtain ⟨_,a⟩ := indexed (j := 30) (kind := .Let 25 long) point (by decide : 5 < 9) rfl
  obtain ⟨_,branch⟩ := indexed (j := 31) (kind := .If (.Copy 25) (EchoFrameCall.longArm sites) [])
    point (by decide : 6 < 9) rfl
  let m := after w x (second w x t)
  let line := cursor w.ctrl.saved (j+1) (waiting body inner 6)
  have test : Segment p g b 1 (cursor w.ctrl.saved j (waiting body inner 5))
      (after w x (first w x t)) line m :=
    flat a (by decide) (by omega) (h.during shorter.short _ _) out.test rfl
  have flag := out.flag
  by_cases over : parsedSize w x = EchoBuffer.overflow
  · simp only [decide_eq_true over] at flag
    simp only [last,destination,if_pos over]
    let arm := fun i => cursor w.ctrl.saved (j+2+i) (.block ⟨EchoFrameCall.longArm sites,i⟩ ::
      waiting body inner 7)
    have take : Segment p g b 1 line m (arm 0) m :=
      instruction branch (by decide) (by omega) (h.during out.typedTest _ _)
        (EchoFrameCall.branchStep h.who flag _) rfl ⟨rfl,rfl⟩
    let d := after w x (halt w x t)
    have write : Segment p g b 1 (arm 0) m (arm 1) d :=
      flat (pc := 32) (sp := sites.stop) (k := .Assign ⟨18,[]⟩ (.Const (.Bool true)))
        rfl (by decide) (by omega) (h.during out.typedTest _ _) out.stop rfl
    have leave : Segment p g b 1 (arm 1) d (cursor w.ctrl.saved (j+4) (body.inside 16)) d :=
      instruction (pc := 33) (sp := sites.exit) (k := .Break 0) rfl (by decide) room
        (h.during out.typedStop _ _)
        (EchoReceive.ordinary h.who rfl (show Raw.Full.perform g (halt w x t) (.Break 0) =
          .ok {data := halt w x t} from rfl)) rfl ⟨rfl,rfl⟩
    exact test.chain (take.chain (write.chain leave))
  simp only [decide_eq_false over] at flag
  simp only [last,destination,if_neg over]
  obtain ⟨_,record⟩ := indexed (j := 34) (kind := .Let 26 EchoFrameCall.record)
    point (by decide : 7 < 9) rfl
  let arm := cursor w.ctrl.saved (j+2) (.block ⟨[],0⟩ :: waiting body inner 7)
  let endAt := cursor w.ctrl.saved (j+2) (waiting body inner 7)
  have take : Segment p g b 1 line m arm m :=
    instruction branch (by decide) (by omega) (h.during out.typedTest _ _)
      (EchoFrameCall.branchStep h.who flag _) rfl ⟨rfl,rfl⟩
  have pop : Segment p g b 1 arm m endAt m :=
    step (a := {}) (h.during out.typedTest _ _) (by change j+2 < b.steps;omega)
      (by change 0 < (47 : Nat);decide) rfl ⟨rfl,rfl⟩
  have alloc : Segment p g b 1 endAt m (cursor w.ctrl.saved (j+3) (waiting body inner 8))
      (after w x (progress w x t)) :=
    flat record (by decide) (by omega) (h.during out.typedTest _ _) out.record rfl
  exact test.chain (take.chain (pop.chain alloc))

#print axioms wide
end Decision
end Scan
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
