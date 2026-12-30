import HostWorkerSharedFinish
import HostWorkerSignalJoint

/-! The atomic continuation has the worker origin required by the
    listener driver. At site 53 a quiet worker can return directly.
    A worker with a waiter needs the distinct cooperative action. -/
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

variable {m : Mutex.Machine}

theorem afterAdd [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (sites : EchoClose.Bundle p g loc body.code counter) (live : EchoClose.Live t x y)
    (room : 20 < b.steps) :
    let k := resumed w body x t old
    InWorker k ∧ locate p b k = some .retire := by
  intro k
  have held : k.aux = Child.rights duo.mu duo.atom := call.carried.held.2
  have fid : k.ctrl.live.fid = 7 := rfl
  have ticks : k.ctrl.ticks = 20 := rfl
  have top : k.ctrl.live.stack = [.block ⟨body.code,7⟩] := rfl
  have start := (workerSite (w := w) (old := old) sites live).1
  change Raw.Full.place Raw.machine k.ctrl.live.stack = 53 at start
  have cost : spent Raw.machine b k.ctrl = false := by
    simp [spent,top,ticks,Nat.not_le_of_lt room]
  refine ⟨⟨fid,by rw [ticks];decide,by rw [held];rfl,by rw [held];rfl,by rw [held];rfl⟩,?_⟩
  rw [locate,sites.worker]
  simp only [Option.bind_eq_bind,Option.bind_some,find,cost,fid,start,beq_self_eq_true]
  rfl

theorem dispatchQuiet [Meaning] (law : ListenerRules p b m)
    (call : Transfer p f g decl body b duo x 0 z q w)
    (worker : EchoStart.Worker p g body sp)
    (sites : EchoClose.Bundle p g loc body.code counter) (live : EchoClose.Live t x 0)
    (accepted : EchoClose.accepts p = true) (range : Raw.Data.inRange .U64 old = true)
    (typedAt : typed p g (EchoClose.saved t (second w x).status) = true)
    (depth : 1 < b.depth) (room : 27 ≤ b.steps) :
    m.dispatch (resumed w body x t old) = .ret Raw.Full.unit := by
  obtain ⟨origin,site⟩ := afterAdd (old := old) call sites live (by omega)
  obtain ⟨_,_,done⟩ := quiet call worker sites live accepted range typedAt depth room
  rw [law.later _ origin,Rounds.action,site]
  simp [done]

theorem dispatchNotice [Meaning] (law : ListenerRules p b m)
    (call : Transfer p f g decl body b duo x 1 z q w)
    (sites : EchoClose.Bundle p g loc body.code counter) (live : EchoClose.Live t x 1)
    (room : 20 < b.steps) :
    m.dispatch (resumed w body x t old) = .fault .invalid := by
  obtain ⟨origin,site⟩ := afterAdd (old := old) call sites live room
  have owner := (workerSite (w := w) (old := old) sites live).2
  rw [law.later _ origin,Rounds.action,site]
  simp only [endAt,sites.worker,Option.bind_eq_bind,Option.bind_some,owner,
    show (some (number 1 .U64) == some (number 0 .U64)) = false by decide,Bool.and_false]
  rfl

#print axioms afterAdd
#print axioms dispatchQuiet
#print axioms dispatchNotice
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
