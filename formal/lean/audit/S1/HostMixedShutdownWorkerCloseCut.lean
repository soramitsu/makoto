import HostMixedShutdownWorkerExitEvaluate

/-! Execute the socket close and status copy from the true outer
    exit at any reachable worker clock, including a post-lock stop. -/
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


namespace Finish
open EchoStart (cursor)
variable {tick : Nat}

def start (w : Start) (x : Int) (body : EchoStart.Body) (t : Store) (tick : Nat) :=
  WorkerTurn.install w (cursor w.ctrl.saved tick body.outside) (after w x t)

def before (w : Start) (body : EchoStart.Body) (tick : Nat) :=
  cursor w.ctrl.saved (tick+2) [.block ⟨body.code,6⟩]

def afterAdd (w : Start) (body : EchoStart.Body) (tick : Nat) :=
  cursor w.ctrl.saved (tick+3) [.block ⟨body.code,7⟩]

def counterAt (w : Start) (x : Int) (body : EchoStart.Body) (t : Store)
    (tick : Nat) : Continuous.Counter :=
  ⟨Buffer.update (start w x body t tick) (before w body tick) (closed w x t),afterAdd w body tick⟩

theorem cut [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (worker : EchoStart.Worker p g body sp)
    (sites : EchoClose.Bundle p g loc body.code counter)
    (live : EchoClose.Live t x y) (good : typed p g t = true)
    (depth : 1 < b.depth) (room : tick+2 ≤ b.steps) :
    Segment p g b 2 (start w x body t tick).ctrl (after w x t)
      (before w body tick) (closed w x t) ∧
    alignedService p g b (before w body tick) (closed w x t) = true ∧
    typed p g (EchoClose.saved t (second w x).status) = true := by
  have d := call.carried
  have who : EchoReceive.Caller p g w.data.host.calls :=
    ⟨sites.worker,by rw [d.service],by rw [d.service],worker.receive.types⟩
  have prepared : EchoClose.Start p g t x y :=
    ⟨good,live.socketAt,live.parentAt,live.open33,live.tickets,fun i _ hi => live.vacant i hi⟩
  have ops := EchoClose.steps (old := 0) (w := (after w x t).world) sites.shape prepared
    (w.data.host.tape 1 (EchoClose.net x)).property (by decide)
  let mid := EchoClose.closed t (second w x).status
  let endStore := EchoClose.saved t (second w x).status
  let m := service w x t
  have one : eng.perform p g (after w x t) EchoClose.close = .ok {data := m mid} :=
    sites.netStep live who.active who.views (after w x t).world (after w x t).tape
  have two : eng.perform p g (m mid) (EchoClose.keep 33 34) = .ok {data := closed w x t} :=
    EchoReceive.ordinary (k := EchoClose.keep 33 34) (s := mid) (t := endStore)
      (a := {}) who rfl ops.copyClose
  have ra : ∀ n tail, alignedService p g b (EchoStart.cursor w.ctrl.saved n tail)
      (after w x t) = true := serviceShape (t := t) call sites depth t good
  have rh : ∀ n tail, alignedService p g b (EchoStart.cursor w.ctrl.saved n tail)
      (m mid) = true := serviceShape (t := t) call sites depth _ ops.local33
  have ru : ∀ n tail, alignedService p g b (EchoStart.cursor w.ctrl.saved n tail)
      (closed w x t) = true := serviceShape (t := t) call sites depth _ ops.local34
  have at50 : body.code[4]? = some ⟨EchoClose.close,50,loc 50⟩ := fetchedAt sites 0
  have at51 : body.code[5]? = some ⟨EchoClose.keep 33 34,51,loc 51⟩ := fetchedAt sites 1
  have shape := sites.shape
  simp only [EchoClose.layout,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at shape
  obtain ⟨_,fn,found,⟨op,_⟩,_⟩ := shape
  have none := (HostDispatch.metadataIff.mp op).2.1
  let line := cursor w.ctrl.saved (tick+1) [.block ⟨body.code,5⟩]
  have first : Segment p g b 1 (start w x body t tick).ctrl (after w x t) line (m mid) := by
    apply Exit.instruction at50 (by decide) (by omega) (ra _ _) one rfl
    simp [Raw.plan,EchoClose.close,Raw.invoke,found,none,Raw.act]
  have next : Segment p g b 1 line (m mid) (before w body tick) (closed w x t) :=
    Exit.instruction at51 (by decide) room (rh _ _) two rfl ⟨rfl,rfl⟩
  exact ⟨first.chain next,ru _ _,ops.local34⟩

#print axioms cut
end Finish
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
