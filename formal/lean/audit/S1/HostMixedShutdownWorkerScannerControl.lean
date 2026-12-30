import HostMixedShutdownWorkerScannerData

/-! Enter the inner scanner, charge its first loop guard, and land
    on the measured-prefix call with the original actors intact. -/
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

def scanLoop (inner : EchoHandoff.Inner) : Raw.Loop :=
  ⟨22,[⟨.Let 19 EchoFrameCall.headOp,23,inner.head⟩],.Copy 19,inner.inv,inner.dec,inner.body⟩

def waiting (body : EchoStart.Body) (inner : EchoHandoff.Inner) (n : Nat) : Raw.Spine Raw.Window :=
  .block ⟨inner.body,n⟩ :: .loop (scanLoop inner) .body false :: body.inside 16

theorem indexed {i j : Nat} {kind : StmtKind}
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (small : i < 9) (hit : (EchoFrameCall.sites sites)[i]? = some (j,kind)) :
    ∃ loc, inner.body[i]? = some ⟨kind,j,loc⟩ := by
  rw [← point.body,List.getElem?_map,List.getElem?_take_of_lt small] at hit
  obtain ⟨⟨op,site,loc⟩,whereAt,equal⟩ := Option.map_eq_some_iff.mp hit
  cases equal
  exact ⟨loc,whereAt⟩

theorem entered (h : Layout p g body sp b x y w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (read : Data p g w x inner t) (startAt : typed p g t = true) (room : 26 ≤ b.steps) :
    Segment p g b 6 (opened w body x t).ctrl (after w x t)
      (cursor w.ctrl.saved 26 (waiting body inner 1)) (after w x (lent w x t)) := by
  obtain ⟨a,idx⟩ := point.loop
  have op : body.loop.body[15]? = some ⟨inner.kind,22,a⟩ := idx
  obtain ⟨_,check⟩ := indexed (j := 24) (kind := checkOp) point (by decide : 0 < 9) rfl
  let top := cursor w.ctrl.saved 23 (.loop (scanLoop inner) .top true :: body.inside 16)
  let tail := Raw.Cont.loop (scanLoop inner) .head false :: body.inside 16
  let test := cursor w.ctrl.saved 24 (.block ⟨(scanLoop inner).head,0⟩ :: tail)
  let endAt := cursor w.ctrl.saved 25 (.block ⟨(scanLoop inner).head,1⟩ :: tail)
  let usedAt := cursor w.ctrl.saved 25 tail
  let start := after w x t
  let checked := after w x (tested w x t)
  let scan := cursor w.ctrl.saved 25 (waiting body inner 0)
  have beginLoop : Segment p g b 1 (opened w body x t).ctrl start top start :=
    instruction op (by decide) (by omega) (h.during startAt _ _) read.beginLoop rfl ⟨rfl,rfl⟩
  have tick : Segment p g b 1 top start test start := by
    apply step (a := {}) (h.during startAt _ _) (by change 23 < b.steps;omega)
      (by change 22 < (47 : Nat);decide) rfl
    simp only [Raw.step,Raw.dispatch,cursor,Raw.phaseStep,
      Nat.not_lt_of_ge (by omega : 24 ≤ b.steps),ite_false]
    exact ⟨rfl,rfl⟩
  have head : Segment p g b 1 test start endAt checked :=
    flat (pc := 23) (k := .Let 19 EchoFrameCall.headOp) (sp := inner.head) rfl (by decide)
      (by omega) (h.during startAt _ _) read.head rfl
  have pop : Segment p g b 1 endAt checked usedAt checked :=
    step (a := {}) (h.during read.typedHead _ _) (by change 25 < b.steps;omega)
      (by change 0 < (47 : Nat);decide) rfl ⟨rfl,rfl⟩
  have gate : Segment p g b 1 usedAt checked scan checked :=
    step (a := {condition := true}) (h.during read.typedHead _ _) (by change 25 < b.steps;omega)
      (by change 22 < (47 : Nat);decide) read.guard ⟨rfl,rfl⟩
  have lend : Segment p g b 1 scan checked (cursor w.ctrl.saved 26 (waiting body inner 1))
      (after w x (lent w x t)) :=
    flat check (by decide) (by omega) (h.during read.typedHead _ _) read.borrow rfl
  exact beginLoop.chain (tick.chain (head.chain (pop.chain (gate.chain lend))))

#print axioms indexed
#print axioms entered
end Scan
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
