import HostTaskClockJobs
import HostMixedRuntime

/-! A separately provisioned scheduler starts from the unchanged
    entry handoff. It must include the constructor driver at its own
    allowance. The outer driver may still perform a constructor. When
    it does, both actions coincide on the whole successor, including
    the oracle cursor. Exhaustion of the inner driver remains a fault. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
variable {q : Mutex.Start} {d : Request} {x : Wrap} {rest : Mutex.Machine}

variable {large : Raw.Budget} {o : Heap.Oracle} {worker : Raw.Budget}
    {a : HostBox.Request emptyObs} {s : Setup}

theorem nestedAction (le : b.steps ≤ large.steps) (depth : b.depth = large.depth)
    (p : Schema.Program) (o : Heap.Oracle) (rest : Driver obs) (v : Node obs) :
    (machine p b o (machine p large o rest)).dispatch v = (machine p large o rest).dispatch v := by
  cases made : make p b v with
  | some d =>
    obtain ⟨_,_,call,_⟩ := (Constructor.prepared made).source
    have room := Nat.lt_of_lt_of_le call.room le
    have same := (sameMake call.room room depth p d 1).1
    have reg : registered p large v d = registered p b v d :=
      funext fun id => (sameMake call.room room depth p d id).2
    simp only [machine,driver,made,same,reg]
  | none =>
    cases packed : wrapper p b v with
    | none => simp only [machine,driver,Constructor.fallback,made,packed]
    | some x =>
      obtain ⟨_,_,_,_,call,_⟩ := (verified packed).call
      have room := Nat.lt_of_lt_of_le call.room le
      obtain ⟨same,reply⟩ := sameWrapper call.room room depth p x o
      have wide := same.trans packed
      simp only [machine,driver,made,exclusive (verified wide),Constructor.fallback,packed,wide,reply]

theorem nested (le : b.steps ≤ large.steps) (depth : b.depth = large.depth)
    (p : Schema.Program) (o : Heap.Oracle) (rest : Driver obs) :
    machine p b o (machine p large o rest) = machine p large o rest := by
  have actions := funext (nestedAction le depth p o rest)
  exact congrArg (fun fn => (⟨fn,rest.wrap⟩ : Driver obs)) actions

def provisioned (p : Schema.Program) (a : HostBox.Request emptyObs)
    (service : Nat) (worker : Raw.Budget) :=
  checkedMachine p (recap a service) worker

theorem separate (le : n ≤ i) (p : Schema.Program) (a : HostBox.Request emptyObs)
    (worker : Raw.Budget) :
    machine p (recap a n).budget a.oracle (provisioned p a i worker) =
      checkedMachine p (recap a i) worker :=
  nested (b := (recap a n).budget) (large := (recap a i).budget) le rfl _ _ _


#print axioms nestedAction
#print axioms nested
#print axioms separate
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
