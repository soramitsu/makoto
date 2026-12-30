import HostWorkerSharedChoice

/-! A nonzero waiter sends a notification at the decoded site.
    The selected worker still has both drops and both returns to run. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y old : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}

def afterPost (w : Start) (body : EchoStart.Body) (loc : Nat → Span) :=
  EchoStart.cursor w.ctrl.saved 24
    [.block ⟨EchoClose.taken loc,1⟩,.block ⟨body.code,10⟩]

theorem workerSite (sites : EchoClose.Bundle p g loc body.code counter)
    (live : EchoClose.Live t x y) :
    let k := resumed w body x t old
    place Raw.machine k.ctrl.live.stack = 53 ∧
      (store k).locals[3]? = some (number y .U64) := by
  have at53 : body.code[7]? = _ := fetchedAt sites 3
  constructor
  · change place Raw.machine [.block ⟨body.code,7⟩] = _
    simp only [Raw.Full.place,Raw.machine,Raw.advance,at53]
    rfl
  change (EchoClose.fetched t (second w x).status old).locals[3]? = _
  simpa [EchoClose.fetched,EchoClose.saved,EchoClose.closed,EchoCounter.put] using live.parentAt

private theorem unparkLeaf (ok : EchoClose.unpark g = true) : g.body = none := by
  unfold EchoClose.unpark at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
  exact ok.1.1.1.1.2

theorem post [Meaning] (call : Transfer p f g decl body b duo x 1 z q w)
    (worker : EchoStart.Worker p g body sp)
    (sites : EchoClose.Bundle p g loc body.code counter) (live : EchoClose.Live t x 1)
    (accepted : EchoClose.accepts p = true) (range : Raw.Data.inRange .U64 old = true)
    (typedAt : typed p g (EchoClose.saved t (second w x).status) = true)
    (depth : 1 < b.depth) (room : 24 ≤ b.steps) :
    Signal.posted p b (resumed w body x t old) =
      some (afterPost w body loc,returned w t x 1 old) := by
  have first := (choice call worker sites live range typedAt depth (by omega)).1
  have seen := recipient (tested call worker sites live range).2.2
  have start := workerSite (w := w) (old := old) sites live
  obtain ⟨h,idx,ok⟩ := sites.signal
  let k := resumed w body x t old
  change Raw.Full.place Raw.machine k.ctrl.live.stack = 53 ∧
    (store k).locals[3]? = some (number 1 .U64) at start
  change run p g b 3 k.ctrl k.data.host = some (atChoice w body loc (decide ((1 : Int) ≠ 0)),
    returned w t x 1 old) at first
  have fid : k.ctrl.live.fid = 7 := rfl
  have ticks : k.ctrl.ticks = 20 := rfl
  have fid' : (atChoice w body loc (decide ((1 : Int) ≠ 0))).live.fid = 7 := rfl
  have found : Signal.site (atChoice w body loc (decide ((1 : Int) ≠ 0))) = true := rfl
  change Signal.posted p b k = _
  simp only [Signal.posted,fid,start.1,start.2,accepted,sites.worker,
    beq_self_eq_true,Bool.and_self,guard,ite_true,pure,Option.bind_eq_bind,Option.bind_some,
    first,fid',found,seen,idx,Option.any_some,ok,ticks]
  simp only [atChoice,EchoStart.cursor,show decide ((1 : Int) ≠ 0) = true by decide,
    EchoClose.taken,EchoClose.notify,Raw.step,Raw.dispatch,Raw.plan,Raw.machine,
    Raw.fetch,List.getElem?_cons_zero,Option.map_some,Raw.advance,Raw.act,
    Raw.invoke,idx,unparkLeaf ok,Bool.and_false,
    Bool.false_eq_true,ite_false,ite_true,Nat.reduceAdd,Nat.not_lt_of_ge room,
    decide_eq_true room,beq_self_eq_true]
  rfl

#print axioms workerSite
#print axioms post
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
