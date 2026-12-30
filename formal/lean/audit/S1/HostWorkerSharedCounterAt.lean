import HostWorkerSharedLocate
import HostWorkerSharedAfterFire

/-! The ordinary listener policy selected on a live closing
    worker requests the exact atomic action used by the local proof. -/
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

open Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
variable {m : Mutex.Machine} {i level minimum slice : Nat} {r : Table}

theorem counterAt [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (code : layout p = true) (sites : EchoClose.Bundle p g loc body.code counter)
    (accepted : EchoClose.accepts p = true) (room : 20 ≤ b.steps)
    (ran : run p g b 2 (closing w body x t).ctrl (after w x t) =
      some (beforeFetch w body,closed w x t))
    (free : (closed w x t).calls.live.store.locals[35]? = some Raw.Full.empty) :
    let v := closing w body x t
    Continuous.counter p b 2 v =
      some ⟨Buffer.update v (beforeFetch w body) (closed w x t), WorkerTurn.control w body⟩ := by
  intro v
  obtain ⟨add,atomic,leaf⟩ := atomicDecl code
  have at52 : body.code[6]? = some ⟨EchoClose.fetch,52,loc 52⟩ := fetchedAt sites 2
  have fid : v.ctrl.live.fid = 7 := rfl
  have rights : v.aux = Child.rights duo.mu duo.atom := call.carried.held.2
  have own : v.aux 2 = some (.shared (.atomic 2)) := by rw [rights];rfl
  have none35 : v.aux 35 = none := by rw [rights];rfl
  change run p g b 2 v.ctrl v.data.host = _ at ran
  simp only [Continuous.counter,sites.worker,accepted,fid,own,none35,ran,
    beq_self_eq_true,Bool.and_self,guard,ite_true,pure,Option.bind_eq_bind,Option.bind_some]
  simp only [beforeFetch,EchoStart.cursor,spent,Raw.machine,Raw.advance,Raw.fetch,at52,
    Option.map_some,Option.isSome_some,beq_self_eq_true,free,Option.isNone_none,
    Bool.and_self,Nat.not_le_of_lt (by omega : 19 < b.steps),decide_false,Bool.and_false,
    Bool.not_false,ite_true,Bool.false_eq_true,ite_false,Raw.step,Raw.dispatch,Raw.plan,
    EchoClose.fetch,Raw.invoke,atomic,leaf,Nat.reduceAdd,Nat.not_lt_of_ge room,Raw.act]
  rfl

#print axioms counterAt
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
