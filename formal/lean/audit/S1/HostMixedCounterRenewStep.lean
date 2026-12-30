import HostMixedCounterRenewListener

/-! Compare each selected constructor action with a funded reference
    action. The constructor ignores the oracle. Publication reads the
    caller bit if funded and the service bit otherwise. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Renew
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept
variable {mode : OptionStep.Mode} {p : Schema.Program} {f g w : Schema.Func}
    {req service : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n k : Nat} {worker b u : Raw.Budget} {o : Heap.Oracle}
    {a : Mutex.Start} {t : Mutex.Table}

theorem create (mk : make p b a = some j) (depth : b.depth = u.depth)
    (room : a.ctrl.ticks < u.steps) (o : Heap.Oracle) (rest : Mutex.Machine) :
    (machine p u o rest).dispatch a = .newCell j.cell (registered p b a j) := by
  obtain ⟨_,_,call,_⟩ := (Constructor.prepared mk).source
  have same := (Clock.sameMake call.room room depth p j 1).1
  have move : registered p u a j = registered p b a j :=
    funext fun i => (Clock.sameMake call.room room depth p j i).2
  simp only [machine,driver,same,mk,move]

theorem publish {x : Constructor.Wrap} {ref : Heap.Oracle}
    (wrap : wrapper p b a = some x) (depth : b.depth = u.depth)
    (room : a.ctrl.ticks < u.steps) (matchBit : o a.data.next = ref a.data.next)
    (rest : Mutex.Machine) :
    (machine p u o rest).dispatch a = .next (Constructor.result p b a x ref) := by
  obtain ⟨_,_,_,_,call,_⟩ := (Constructor.verified wrap).call
  obtain ⟨same,result⟩ := Clock.sameWrapper call.room room depth p x o
  have wide := same.trans wrap
  have value := result.trans (answer matchBit)
  simp only [machine,driver,exclusive (Constructor.verified wide),Constructor.fallback,wide,value]

theorem renewed (wide : 0 < slice) (minimum : Nat) (a : Mutex.Start) :
    a.ctrl.ticks < Clock.allowedUntil minimum slice a :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right wide) (Clock.included _ _ _).2

theorem issued (mk : make p b a = some j) (off : Off a) (wide : 0 < slice)
    (depth : b.depth = req.budget.depth) (levelEq : req.budget.depth = service.budget.depth) :
    let d := serving p service level minimum slice worker mode
    (machine p req.budget req.oracle d).dispatch a =
      .newCell j.cell (registered p b a j) := by
  intro d
  by_cases room : a.ctrl.ticks < req.budget.steps
  · exact create mk depth room _ _
  rw [delegated off (Nat.le_of_not_lt room)]
  exact create (u := (Entry.recap service (Clock.allowedUntil minimum slice a)).budget)
    mk (depth.trans levelEq) (renewed wide minimum a) _ _

def policy (req service : HostBox.Request emptyObs) (a : Mutex.Start) :=
  if a.ctrl.ticks < req.budget.steps then req.oracle a.data.next else service.oracle a.data.next

theorem wrapped {x : Constructor.Wrap} {ref : Heap.Oracle}
    (wrap : wrapper p b a = some x) (off : Off a) (wide : 0 < slice)
    (depth : b.depth = req.budget.depth) (levelEq : req.budget.depth = service.budget.depth)
    (bit : policy req service a = ref a.data.next) :
    let d := serving p service level minimum slice worker mode
    (machine p req.budget req.oracle d).dispatch a = .next (Constructor.result p b a x ref) := by
  intro d
  unfold policy at bit
  split at bit
  next room => exact publish wrap depth room bit _
  next no =>
    rw [delegated off (Nat.le_of_not_lt no)]
    exact publish (u := (Entry.recap service (Clock.allowedUntil minimum slice a)).budget)
      wrap (depth.trans levelEq) (renewed wide minimum a) bit _

#print axioms create
#print axioms publish
#print axioms renewed
#print axioms issued
#print axioms wrapped
end Reader.Limit.Decision.FirstWrap.Counter.Renew
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
