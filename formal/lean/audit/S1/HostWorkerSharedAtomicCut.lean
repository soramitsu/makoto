import HostWorkerSharedChecked

/-! Execute close and the status copy with the continuous machine.
    At the next site the old word has yet to be supplied. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open EchoReceive (localType)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y old : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}
    {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}

open WorkerTurn (Mem Config)

def beforeFetch (w : Start) (body : EchoStart.Body) :=
  EchoStart.cursor w.ctrl.saved 19 [.block ⟨body.code,6⟩]

theorem atomicCut [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (worker : EchoStart.Worker p g body sp)
    (sites : EchoClose.Bundle p g loc body.code counter)
    (live : EchoClose.Live t x y) (good : typed p g t = true)
    (depth : 1 < b.depth) (room : 19 ≤ b.steps) :
    run p g b 2 (closing w body x t).ctrl (after w x t) =
      some (beforeFetch w body,closed w x t) ∧
    alignedService p g b (beforeFetch w body) (closed w x t) = true := by
  have d := call.carried
  have who : EchoReceive.Caller p g w.data.host.calls :=
    ⟨sites.worker,by rw [d.service],by rw [d.service],worker.receive.types⟩
  have start : EchoClose.Start p g t x y :=
    ⟨good,live.socketAt,live.parentAt,live.open33,live.tickets,fun i _ hi => live.vacant i hi⟩
  have ops := EchoClose.steps (old := 0) (w := (after w x t).world) sites.shape start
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
  refine ⟨?_,ru _ _⟩
  have at50 : body.code[4]? = some ⟨EchoClose.close,50,loc 50⟩ := fetchedAt sites 0
  have at51 : body.code[5]? = some ⟨EchoClose.keep 33 34,51,loc 51⟩ := fetchedAt sites 1
  have shape := sites.shape
  simp only [EchoClose.layout,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at shape
  obtain ⟨_,fn,found,⟨op,_⟩,_⟩ := shape
  have none := (HostDispatch.metadataIff.mp op).2.1
  change run p g b 2 (EchoStart.cursor w.ctrl.saved 17 body.outside) (after w x t) = _
  simp only [alignedService,EchoStart.cursor] at ra rh ru
  simp only [EchoClose.close,EchoClose.keep] at one two
  simp only [run,beforeFetch,EchoStart.cursor,EchoStart.Body.outside,ra,rh,ru,spent,effectAt,
    Raw.step,Raw.dispatch,Raw.plan,Raw.act,Raw.atom,Raw.invoke,found,none,
    Bool.and_false,Bool.false_eq_true,ite_false,ite_true,one,two,
    Nat.not_lt_of_ge (by omega : 18 ≤ b.steps),Nat.not_lt_of_ge room,
    Raw.machine,Raw.advance,Option.map_some,Nat.reduceAdd,Raw.fetch,at50,at51,
    EchoClose.close,EchoClose.keep,Option.isSome_some,Nat.not_le_of_lt (by omega : 17 < b.steps),
    Nat.not_le_of_lt (by omega : 18 < b.steps),decide_false,Bool.not_false,Bool.and_self,
    guard,pure,Option.bind_eq_bind,Option.bind_some]

theorem atomicDestination (exit : EchoHandoff.Closing (EchoStart.initialized x y) t) :
    (closed w x t).calls.live.store.locals[35]? = some Raw.Full.empty := by
  change (EchoClose.saved t (second w x).status).locals[35]? = _
  have none : t.locals[35]? = some Raw.Full.empty := (exit.tail 35 (by decide)).trans rfl
  simpa [EchoClose.saved,EchoCounter.put,EchoClose.closed] using none

theorem atomicReady [Meaning] (h : Prefix p f g decl body b x y z q w)
    (worker : EchoStart.Worker p g body sp)
    (sites : EchoClose.Bundle p g loc body.code counter)
    (tested : statusTypes p = true) (pos : 0 < x) (waiter : y = 0 ∨ y = 1)
    (depth : 1 < b.depth) (room : 19 ≤ b.steps) (no : (reply w x).status ≤ 0)
    (hit : receive p b q = some (true,closing w body x t)) :
    run p g b 2 (closing w body x t).ctrl (after w x t) =
      some (beforeFetch w body,closed w x t) ∧
    alignedService p g b (beforeFetch w body) (closed w x t) = true ∧
    (closed w x t).calls.live.store.locals[35]? = some Raw.Full.empty := by
  have good := typedAtBreak h.transferred worker tested pos waiter (by omega) no hit
  obtain ⟨s,ran⟩ := h.ran
  rw [if_neg (Int.not_lt.mpr no)] at ran
  obtain ⟨seen,_,exit,live,_⟩ := ran
  have same : s = t := congrArg store (Prod.mk.inj (Option.some.inj (seen.symm.trans hit))).2
  subst s
  obtain ⟨go,al⟩ := atomicCut h.transferred worker sites live good depth room
  exact ⟨go,al,atomicDestination exit⟩

#print axioms atomicCut
#print axioms atomicDestination
#print axioms atomicReady
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
