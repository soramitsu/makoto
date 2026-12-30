import HostMixedCounterParent

/-! No scheduled worker exists yet. Recover the complete task table,
    including its fresh identifier and both registered cell values. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}

    {minimum slice level : Nat} {worker : Raw.Budget} {service : HostBox.Request emptyObs}
    {g w : Schema.Func} {b : Raw.Budget} {o : Heap.Oracle}

theorem sameTasks {t : Mutex.Table} {v : Mutex.Start} (only : Only t v)
    (fresh : t.tasks.next = 2) : t.tasks = (freshTable v).tasks := by
  have read : t.tasks.read = (freshTable v).tasks.read := by
    funext i
    by_cases hit : i = 1
    · subst i
      exact only.1
    exact (only.2 _ hit).trans ((alone v).2 _ hit).symm
  change Tasks.Table.mk t.tasks.next t.tasks.read =
    Tasks.Table.mk 2 (freshTable v).tasks.read
  rw [fresh,read]

theorem concrete (mk : make p req.budget (node req r x q addr y) = some j)
    (which : j.atSite = Decision.instruction)
    (paid : (position r x q y).ticks+1 < req.budget.steps) (d : Driver emptyObs) :
    let a := start p req r x q addr y j
    let t := before p req r x q addr y j
    afterGrant p req a t (code r x q) = launch (node req r x q addr y) j (code r x q) := by
  intro a t
  obtain ⟨only,_,two,_⟩ := base mk paid d
  have live := (single only two p req).resume
    (readyAt (code r x q) (a.ctrl.ticks+2) (output p req a))
  let u := afterGrant p req a t (code r x q)
  have small : t.tasks.next = 2 ∧ t.cells = Tasks.Table.empty.push j.cell := by
    unfold t before
    rw [FirstWrap.resume,if_pos (show (node req r x q addr y).ctrl.ticks+1 < req.budget.steps from paid)]
    exact ⟨rfl,rfl⟩
  change Only u _ at live
  rw [frame which] at live
  have cells : u.cells = (Tasks.Table.empty.push j.cell).push ⟨.atomic,3,EchoCounter.word 0⟩ := by
    exact congrArg (fun z => z.push (request a).cell) small.2
  change Tasks.Pool.mk u.tasks u.cells = _
  rw [sameTasks live small.1,cells]
  rfl

#print axioms sameTasks
#print axioms concrete
end Reader.Limit.Decision.FirstWrap.Counter
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
