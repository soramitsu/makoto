import HostMixedShutdownWorkerCloseCut

/-! The two close operations precede the first shared action.
    Show that both worker scanners reach exactly the same atomic cursor. -/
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


theorem atAdd (sites : EchoClose.Bundle p g loc body.code counter)
    (room : tick+3 ≤ b.steps)
    (path : Segment p g b 2 (start w x body t tick).ctrl (after w x t)
      (before w body tick) (closed w x t)) :
    locate p b (start w x body t tick) = some (.add 2) := by
  have at52 : body.code[6]? = some ⟨EchoClose.fetch,52,loc 52⟩ := fetchedAt sites 2
  have fetch : Raw.machine.fetch ⟨body.code,6⟩ =
      some (⟨EchoClose.fetch,52,loc 52⟩,⟨body.code,7⟩) := by
    simp only [Raw.machine,Raw.advance,at52,Option.map_some]
  have free : spent Raw.machine b (before w body tick) = false := by
    simp only [before,cursor,spent,fetch,Option.isSome_some,Bool.true_and,decide_eq_false_iff_not]
    omega
  have enough : 2 ≤ Raw.rank b (start w x body t tick).ctrl := by
    simp only [Raw.rank,start,WorkerTurn.install,cursor]
    omega
  obtain ⟨fuel,eq⟩ := Nat.exists_eq_add_of_le enough
  rw [locate,sites.worker]
  change find p g b (Raw.rank b (start w x body t tick).ctrl+1) 0 _
    (after w x t) = _
  rw [eq,Nat.add_assoc,path.search,find,free]
  simp only [before,cursor,Raw.Full.place,fetch]
  rfl

theorem reached [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (code : Duration.layout p = true) (sites : EchoClose.Bundle p g loc body.code counter)
    (accepted : EchoClose.accepts p = true) (room : tick+3 ≤ b.steps)
    (ran : run p g b 2 (start w x body t tick).ctrl (after w x t) =
      some (before w body tick,closed w x t))
    (free : (closed w x t).calls.live.store.locals[35]? = some Raw.Full.empty) :
    let v := start w x body t tick
    Continuous.counter p b 2 v =
      some ⟨Buffer.update v (before w body tick) (closed w x t), afterAdd w body tick⟩ := by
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
  simp only [before,afterAdd,EchoStart.cursor,spent,Raw.machine,Raw.advance,Raw.fetch,at52,
    Option.map_some,Option.isSome_some,beq_self_eq_true,free,Option.isNone_none,
    Bool.and_self,Nat.not_le_of_lt (by omega : tick+2 < b.steps),decide_false,Bool.and_false,
    Bool.not_false,ite_true,Bool.false_eq_true,ite_false,Raw.step,Raw.dispatch,Raw.plan,
    EchoClose.fetch,Raw.invoke,atomic,leaf,Nat.reduceAdd,Nat.not_lt_of_ge room,Raw.act]
  rfl


#print axioms atAdd
#print axioms reached
end Finish
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
