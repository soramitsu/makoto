import EchoPoolExit
import EchoPoolListener

/-! A finite closing schedule for the last accepted socket. The
    completion counter is one fetch away from the configured limit.
    The worker receives a live store and an admitted network tape.
    Its closing answer and the listener's answer are the exact words
    supplied to the scheduler projection. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Joint
open Schema Raw Full Goal Capture Tasks Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {d : Turn.Code} {c : EchoParent.Cells}
  {obs : Machine.Obs} {m : Calls.State} {fd old : Int} {s : Store}
  {w : IOState obs}

def Returns (p : Schema.Program) (d : Turn.Code) (c : EchoParent.Cells)
    (s : Store) (fd old : Int) (w : IOState obs) :=
  let reply := (w.tape 0 (EchoClose.net fd)).val
  let finalStore := EchoClose.last s reply.status old 1
  EchoClose.LiveDone p d.fn s w.world obs reply 1 old ∧
  EchoClose.Released d.fn c.mu c.atom ∧
  Raw.plan p {condition := true} (EchoClose.conditional d.sp) =
    .enter [⟨EchoClose.notify,56,d.sp 56⟩] ∧
  (∀ up : Calls.Act, ∀ rest room input,
    let current : Calls.State := ⟨⟨7,finalStore,[],[],none⟩,input,up::rest,room⟩
    Calls.answer p current finalStore Full.unit =
      .ok {data := ⟨{up with store := {up.store with retired := finalStore.retired ++ up.store.retired}},
        input,rest,room+1⟩}) ∧
  ∀ z : Config Window, ∀ b : Budget, z.live.fid = 7 → z.live.unlock = false →
    z.live.stack = [.block ⟨d.point.body,4⟩] → z.live.waited = false →
    z.ticks + EchoClose.cost true ≤ b.steps → z.saved.length ≤ b.depth →
    EchoExit.exits z (EchoClose.cost true)
      (Raw.run Raw.machine p b z (EchoClose.choicesFor true))

theorem returns (site : Turn.Site p d) (close : Turn.Finish p d m fd 1 s w)
    (typed : Data.inRange .U64 old = true) (c : EchoParent.Cells) :
    Returns p d c s fd old w := by
  have fin := site.exit.close
  refine ⟨close.2.2 old typed,EchoClose.released fin.roots _ _,rfl,?_,?_⟩
  · intro up rest room input
    exact fin.answer close.1.free _ _ _ up rest room input
  · intro z b fid ordinary atClose fresh time depth
    exact EchoExit.finishPath (x := d.point) fin.control fid ordinary atClose fresh 1 time depth

variable {f : Func} {fa : EchoParent.FailureSpans} {setup : EchoParent.SetupSpans}
    {sp : EchoParent.Spans} {up : Store} {listener : Int} {r : Pool}
    {root : Tag} {spec : Tasks.Spec Node EchoLock.V} {x y : Nat}
    {b : Budget} {fuel : Nat}

theorem lastWorker (fork : EchoParent.Fork p c fd 1 up)
    (entry : EchoParent.Site p f fa setup sp) (site : Turn.Site p d)
    (ok : EchoDetach.check p = true) (suffix : Listener.accepts p f = true)
    (poll : EchoParent.Poll up listener (plus old) 1 (plus old)) (late : Listener.Late up)
    (typed : Data.inRange .U64 old = true) (finite : plus old ≠ 0)
    (good : Good owns r) (valid : r.Valid spec root)
    (live : r.tasks.read mainId = some (.live 10 (start c fd 1)))
    (stats : r.cells.read c.mutexId = some ⟨.mutex,2,tally x y⟩) (le : y ≤ x)
    (count : r.cells.read c.counterId = some ⟨.atomic,c.counterTag,EchoCounter.word old⟩)
    (active : m.live.fid = 7) (views : m.live.views = []) (room : 0 < m.room)
    (worker : Budget) (space : 11 ≤ worker.steps) (depth : 1 < worker.depth)
    (sendDepth : 0 < b.depth) (steps : d.bound ≤ b.steps) (enough : 10*d.bound+4 ≤ fuel)
    (base : Meaning) (w : IOState obs) (caller : Calls.State)
    (running : caller.live.fid = 10) (clear : caller.live.views = []) :
    EchoParent.FirstRead p d.fn d.body d.span c fd 1 (c.worker fd 1) m w.world w.tape worker ∧
    ∃ es last z,
      Stream p d m fd 1 base b fuel r.tasks.next 0 (EchoStart.initialized fd 1)
        w initial 0 es last z ∧ Ordered p es ∧
      es.all (agrees p d.stmt c.mutexId c.counterId c.counterTag r.tasks.next) = true ∧
      Turn.Finish p d m fd 1 last z ∧ Returns p d c last fd old z ∧
      let workerReply := (z.tape 0 (EchoClose.net fd)).val
      let listenerStatus := EchoParent.status (Machine.tail z.tape) (Listener.net listener)
      let checkStore := Listener.saved up listenerStatus
      let a : Tail := ⟨f,checkStore,d.atomic,workerReply.status,listenerStatus⟩
      Listener.Checked p f caller up listener (plus old) sp (EchoClose.charged z.world)
        (Machine.tail z.tape) checkStore ∧
      Terminal ⟨p,d.stmt,c,es,⟨26,2⟩,26,blocked⟩ a r fd 1 old x y := by
  obtain ⟨read,es,last,z,u,stream,done,order,seen,run⟩ :=
    fromFork fork site active views room worker space depth sendDepth steps enough base w
      blocked good valid live stats le
  have who : EchoParent.Caller p f caller := ⟨entry.fn,running,clear⟩
  have close := Listener.shutdown who suffix poll finite late sp
    (EchoClose.charged z.world) (Machine.tail z.tape)
  refine ⟨read,es,last,z,stream,order,seen,done,returns site done typed c,close,?_⟩
  exact terminal run fork ok site.exit.close.recognized count close.2.2.2.2.2.1

#print axioms returns
#print axioms lastWorker
end Makoto.S1.HostLive.StaticFlow.Worker.Joint
