import HostMixedShutdownWorkerRoundInner

/-! Between the new receive and the first parser instruction,
    PC22 installs the loop and PC23 checks the enlarged prefix. -/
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
open Scan (scanLoop waiting)
open Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint.Workers (roundWatch)
variable {s : Store} {len : Nat}

def width (w : Start) (x : Int) (bs : Host.Bytes) (index : Nat) :=
  index + (response w x bs index).status.toNat

theorem enter (h : Layout p g body sp b x y w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (check : Scan.types p = true)
    (read : EchoHandoff.Opened t s x bs index n (response w x bs index))
    (typedAt : typed p g s = true)
    (depth : 0 < w.data.host.calls.room) (room : tick+4 ≤ b.steps) :
    let len := width w x bs index
    typed p g (EchoFrameCall.headState s len) = true ∧
    Before p g b 5 (sampleAt w x body s tick) (atDrain w x body inner s len tick) := by
  intro len
  have who := h.who
  have first : Machine.perform p (after w x s) inner.kind = .ok {data := after w x s} := by
    simp only [EchoHandoff.Inner.kind,after,Machine.perform,Machine.marked,Bool.false_eq_true,if_false,
      Machine.put,Calls.perform,who.active,who.fn,must,bind,Except.bind,who.views,Calls.inside]
    simp [Raw.Full.perform,require,Machine.ordinary,pure,Except.pure]
  obtain ⟨_,branch,_⟩ := point.launch who.active who.views read depth
    (Host.charge (request x).call.op w.data.host.world) (Machine.tail w.data.host.tape)
  simp only [Scan.types,who.fn,Option.any_some,Bool.and_eq_true] at check
  have typedHead : typed p g (EchoFrameCall.headState s len) = true :=
    localWrite typedAt check.1.1 (Static.hasFits (by rfl) .bit)
  obtain ⟨a,idx⟩ := point.loop
  have op : body.loop.body[15]? = some ⟨inner.kind,22,a⟩ := idx
  let top := cursor w.ctrl.saved (tick+1) (.loop (scanLoop inner) .top true :: body.inside 16)
  let tail := Raw.Cont.loop (scanLoop inner) .head false :: body.inside 16
  let test := cursor w.ctrl.saved (tick+2) (.block ⟨(scanLoop inner).head,0⟩ :: tail)
  let endAt := cursor w.ctrl.saved (tick+3) (.block ⟨(scanLoop inner).head,1⟩ :: tail)
  let usedAt := cursor w.ctrl.saved (tick+3) tail
  let start := after w x s
  let checked := after w x (EchoFrameCall.headState s len)
  let scan := cursor w.ctrl.saved (tick+3) (waiting body inner 0)
  have beginLoop : Segment p g b 1 (sampleAt w x body s tick).ctrl start top start :=
    instruction op (by decide) (by omega) (h.during typedAt _ _) first rfl ⟨rfl,rfl⟩
  have innerStep : Segment p g b 1 top start test start := by
    apply step (a := {}) (h.during typedAt _ _) (by change tick+1 < b.steps;omega)
      (by change 22 < (47 : Nat);decide) rfl
    simp only [Raw.step,Raw.dispatch,cursor,Raw.phaseStep,
      Nat.not_lt_of_ge (by omega : tick+2 ≤ b.steps),ite_false]
    exact ⟨rfl,rfl⟩
  have head : Segment p g b 1 test start endAt checked :=
    flat (pc := 23) (k := .Let 19 EchoFrameCall.headOp) (sp := inner.head) rfl (by decide)
      (by omega) (h.during typedAt _ _) (EchoFrameCall.beginHead who read.start.toSlots read.start.used).1 rfl
  have pop : Segment p g b 1 endAt checked usedAt checked :=
    step (a := {}) (h.during typedHead _ _) (by change tick+3 < b.steps;omega)
      (by change 0 < (47 : Nat);decide) rfl ⟨rfl,rfl⟩
  have gate : Segment p g b 1 usedAt checked scan checked :=
    step (a := {condition := true}) (h.during typedHead _ _) (by change tick+3 < b.steps;omega)
      (by change 22 < (47 : Nat);decide) branch ⟨rfl,rfl⟩
  refine ⟨typedHead,beginLoop.chain (innerStep.chain (head.chain (pop.chain gate))),
    who.fn,rfl,rfl,fun _ _ => rfl,?_⟩
  change 5 + (10 * (b.steps - (tick+3)) + (15 + (w.ctrl.saved.map Raw.bill).sum) + 1) ≤
    10 * (b.steps - (tick)) + (9 + (w.ctrl.saved.map Raw.bill).sum) + 1
  omega

#print axioms enter
end Rounds
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
