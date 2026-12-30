import HostTaskClockRenewSetup

/-! At a supplied service clock with room for the selected call,
    constructor priority is independent of the scan deadline. The
    offered call must have room at both clocks whenever the outer
    driver accepts it. This covers larger as well as smaller scans. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
variable {q : Mutex.Start} {d : Request} {x : Wrap} {rest : Mutex.Machine}

variable {large : Raw.Budget} {worker : Raw.Budget} {minimum slice : Nat}
    {a : HostBox.Request emptyObs} {s : Setup}

theorem coveredAction (depth : b.depth = large.depth)
    (p : Schema.Program) (o : Heap.Oracle) (rest : Driver obs) (v : Node obs)
    (room : v.ctrl.ticks < large.steps) :
    (machine p b o (machine p large o rest)).dispatch v = (machine p large o rest).dispatch v := by
  rcases Nat.le_total b.steps large.steps with le|le
  · exact nestedAction le depth p o rest v
  have early := Nat.lt_of_lt_of_le room le
  have same (j : Constructor.Site) : caller p b v j = caller p large v j := by
    simp only [caller,early,room,depth]
  have tick : Constructor.next p b v = Constructor.next p large v :=
    congrArg (fun event => event.state) (sameEvent room early depth {})
  have reg : registered p b v = registered p large v :=
    funext fun d => funext fun id => (sameMake room early depth.symm p d id).2
  have eq : (machine p b o (machine p large o rest)).dispatch v =
      (machine p large o (machine p large o rest)).dispatch v := by
    simp only [machine,driver,Constructor.fallback,make,wrapper,same,reg,result,tick]
  exact eq.trans (nestedAction (Nat.le_refl _) rfl p o rest v)

theorem activeDispatch (pos : 0 < slice) (n minimum : Nat)
    (p : Schema.Program) (a : HostBox.Request emptyObs) (worker : Raw.Budget) (q : Mutex.Start) :
    (machine p (recap a n).budget a.oracle (renew p a minimum slice worker)).dispatch q =
      (renew p a minimum slice worker).dispatch q := by
  let j := allowedUntil minimum slice q
  let supplied := checkedMachine p (recap a j) worker
  have agree : (renew p a minimum slice worker).dispatch q = supplied.dispatch q := rfl
  have lifted : (machine p (recap a n).budget a.oracle (renew p a minimum slice worker)).dispatch q =
      (machine p (recap a n).budget a.oracle supplied).dispatch q := by
    simp only [machine,driver,Constructor.fallback,agree]
  have larger : q.ctrl.ticks + slice ≤ j := (included q minimum slice).2
  have room : q.ctrl.ticks < j := by omega
  exact lifted.trans (coveredAction (b := (recap a n).budget)
    (large := (recap a j).budget) rfl p a.oracle (checkedTail p (recap a j) worker) q room)

theorem activeEntry (pos : 0 < slice) (n minimum : Nat)
    (p : Schema.Program) (a : HostBox.Request emptyObs) (worker : Raw.Budget) :
    machine p (recap a n).budget a.oracle (renew p a minimum slice worker) =
      renew p a minimum slice worker := by
  have same := funext (activeDispatch pos n minimum p a worker)
  exact congrArg (fun fn => (⟨fn,(renew p a minimum slice worker).wrap⟩ : Mutex.Machine)) same


#print axioms coveredAction
#print axioms activeDispatch
#print axioms activeEntry
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
