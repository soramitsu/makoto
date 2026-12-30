import HostMixedCounterTableEq
import HostMixedWrapRenewReady

/-! A scheduler obligation remains exactly on two grants. Each
    allocation consults the caller while funded, the service otherwise.
    Its cursor and the continuation come from the original listener. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Both
open FirstWrap.Counter
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {mode : OptionStep.Mode} {p : Schema.Program}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}

    {minimum slice level : Nat} {worker : Raw.Budget} {service : HostBox.Request emptyObs}
    {g w : Schema.Func} {b : Raw.Budget} {o : Heap.Oracle}

def allows (req service : HostBox.Request emptyObs) (n offset i : Nat) : Bool :=
  if n+offset < req.budget.steps then req.oracle (req.next+i) else service.oracle (req.next+i)

def required (req service : HostBox.Request emptyObs) (m : Mutex.Machine)
    (v : Mutex.Start) (j : Constructor.Request) (body : Raw.Block) : Prop :=
  allows req service v.ctrl.ticks 1 0 = true →
    allows req service v.ctrl.ticks 6 1 = true →
      Offset.Alone.Safe m (.running (launch v j body))

theorem schedule (h : Context p req r x q addr cap) (ok : Counter.checked p = true)
    (id : req.fid = 10) (filled : Filled p r x y)
    (time : (position r x q y).ticks < req.budget.steps)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (wide : 3 ≤ slice) (depth : req.budget.depth = service.budget.depth) :
    let v := node req r x q addr y
    let d := serving p service level minimum slice worker mode
    let m := machine p req.budget req.oracle d
    Runtime p req d (.handoff v) ↔ required req service m v j (code r x q) := by
  intro v d m
  let n := (position r x q y).ticks
  obtain ⟨_,_,shape⟩ := layoutOK h ok
  have which := (FirstWrap.Renew.slot h shape.options filled time mk).1
  by_cases room : n+1 < req.budget.steps
  · refine (twice (minimum := minimum) (worker := worker) (mode := mode) (level := level)
      h ok id filled room mk wide depth).trans ?_
    let z := Renew.reference req service r x q y
    have large : n+2+3+1 < z.budget.steps := Renew.clock req service n
    have seen : make p z.budget (node z r x q addr y) = some j :=
      (Renew.sameFirst mk room service n).1
    unfold suffix required
    dsimp only
    rw [concrete seen which (by change n+1 < z.budget.steps;omega) d]
    have paid : v.ctrl.ticks+1 < req.budget.steps := room
    simp only [allows,paid,if_true,Nat.add_zero]
    rfl
  let z := FirstWrap.Renew.reference req service n
  have large : n+2+3+1 < z.budget.steps := FirstWrap.Renew.clock req service n
  have seen : make p z.budget (node z r x q addr y) = some j :=
    (FirstWrap.Renew.funded mk time service).1
  have valid : Context p z r x q addr cap := FirstWrap.Renew.context h service n
  refine (FirstWrap.Renew.scheduled (minimum := minimum) (worker := worker) (mode := mode) (level := level)
    h ok id filled time (Nat.le_of_not_gt room) mk wide depth).trans ?_
  have paid : ¬ v.ctrl.ticks+1 < req.budget.steps := room
  have short : ¬ v.ctrl.ticks+6 < req.budget.steps := by omega
  obtain ⟨first,second⟩ := FirstWrap.Renew.bits req service n
  unfold required
  simp only [allows,paid,short,if_false,Nat.add_zero]
  rw [first]
  apply forall_congr'
  intro _
  refine (settled (service := service) (minimum := minimum) (worker := worker) (mode := mode) (level := level)
    valid shape filled seen which large wide req.budget req.oracle).trans ?_
  dsimp only
  rw [second,concrete seen which (by change n+1 < z.budget.steps;omega) d]
  rfl

#print axioms schedule
end Reader.Limit.Decision.FirstWrap.Counter.Both
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
