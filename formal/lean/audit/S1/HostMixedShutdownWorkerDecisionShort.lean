import HostMixedShutdownWorkerDecisionCopy

/-! Use the checked instructions at sites 26 through 29. A zero
    frame exits the inner loop, and the other arm returns to PC 5. -/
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

def testedAt (w : Start) (body : EchoStart.Body) (inner : EchoHandoff.Inner) (j : Nat) :=
  cursor w.ctrl.saved (j+2) (waiting body inner 4)

theorem compare (h : Layout p g body sp b x y w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (ok : typed p g (workerStore w x t) = true) (out : Copied p g w x t)
    (room : j+2 ≤ b.steps) :
    Segment p g b 2 (resumed w x body inner t j).ctrl (after w x (workerStore w x t))
      (testedAt w body inner j) (after w x (first w x t)) := by
  obtain ⟨_,a⟩ := indexed (j := 26) (kind := .Let 23 (.Use (.Copy 22))) point
    (by decide : 2 < 9) rfl
  obtain ⟨_,d⟩ := indexed (j := 27) (kind := .Let 24 small) point (by decide : 3 < 9) rfl
  have copy : Segment p g b 1 (cursor w.ctrl.saved j (waiting body inner 2))
      (after w x (workerStore w x t)) (cursor w.ctrl.saved (j+1) (waiting body inner 3))
      (after w x (lengthAt w x t)) :=
    flat a (by decide) (by omega) (h.during ok _ _) out.copy rfl
  have test : Segment p g b 1 (cursor w.ctrl.saved (j+1) (waiting body inner 3))
      (after w x (lengthAt w x t)) (testedAt w body inner j) (after w x (first w x t)) :=
    flat d (by decide) room (h.during out.valid _ _) out.compare rfl
  exact copy.chain test

def next (body : EchoStart.Body) (inner : EchoHandoff.Inner) (k : Nat) :=
  if k = 0 then body.inside 16 else waiting body inner 5

theorem short (h : Layout p g body sp b x y w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (out : Copied p g w x t) (room : j+4 ≤ b.steps) :
    Segment p g b 2 (testedAt w body inner j) (after w x (first w x t))
      (cursor w.ctrl.saved (j + if parsedSize w x = 0 then 4 else 3)
        (next body inner (parsedSize w x))) (after w x (first w x t)) := by
  obtain ⟨_,a⟩ := indexed (j := 28) (kind := .If (.Copy 24) (EchoFrameCall.shortArm sites) [])
    point (by decide : 4 < 9) rfl
  let m := after w x (first w x t)
  have flag := out.flag
  by_cases zero : parsedSize w x = 0
  · simp only [decide_eq_true zero] at flag
    simp only [next,zero,if_true]
    let branch := cursor w.ctrl.saved (j+3) (.block ⟨EchoFrameCall.shortArm sites,0⟩ ::
      waiting body inner 5)
    have take : Segment p g b 1 (testedAt w body inner j) m branch m :=
      instruction a (by decide) (by omega) (h.during out.short _ _)
        (EchoFrameCall.branchStep h.who flag _) rfl ⟨rfl,rfl⟩
    have leave : Segment p g b 1 branch m (cursor w.ctrl.saved (j+4) (body.inside 16)) m :=
      instruction (pc := 29) (sp := sites.short) (k := .Break 0) rfl (by decide) room
        (h.during out.short _ _)
        (EchoReceive.ordinary h.who rfl (show Raw.Full.perform g (first w x t) (.Break 0) =
          .ok {data := first w x t} from rfl)) rfl ⟨rfl,rfl⟩
    exact take.chain leave
  simp only [decide_eq_false zero] at flag
  simp only [next,if_neg zero]
  let branch := cursor w.ctrl.saved (j+3) (.block ⟨[],0⟩ :: waiting body inner 5)
  have take : Segment p g b 1 (testedAt w body inner j) m branch m :=
    instruction a (by decide) (by omega) (h.during out.short _ _)
      (EchoFrameCall.branchStep h.who flag _) rfl ⟨rfl,rfl⟩
  have leave : Segment p g b 1 branch m (cursor w.ctrl.saved (j+3) (waiting body inner 5)) m :=
    step (a := {}) (h.during out.short _ _) (by change j+3 < b.steps;omega)
      (by change 0 < (47 : Nat);decide) rfl ⟨rfl,rfl⟩
  exact take.chain leave

#print axioms compare
#print axioms short
end Decision
end Scan
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
