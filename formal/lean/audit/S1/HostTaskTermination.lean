import HostTaskCeiling

/-! Even when either Gate call is cut off by its budget, the driver
    returns within the combined allowance under every scheduler. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Gate
open Schema Raw.Full HostLive GateRaw
open Machine.VC.Depth
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

variable {p : Schema.Program} {f h : Func} {obs : Obs} {draw main : Control}
  {i depth : Nat} {store : Store} {bs : List UInt8}

variable [Goal.Meaning] [DecidableEq (Pair.Payload obs)]

theorem bounded (verified : Bundle.Depth.verify bs = true) :
    ∃ p, (∀ q, Raw.Represents bs q ↔ q = p) ∧
      (∀ next, Package.AllGoals p next ∧ Package.Correct p next) ∧
      ∀ a b : Limits, 0 < a.budget.depth → 0 < b.budget.depth →
      let D := Pair.driver (job a 6) (job b 5) obs
      let S := Pair.invariant (accepts obs a 6) (accepts obs b 5) obs
      Correct p D S 0 .fork ∧
      Tasks.Bound.finishes (machine p D) (S.result 0)
        (a.fuel + b.fuel + 10) (Tasks.initial 0 (.task .fork)) := by
  obtain ⟨p,read,checked,safe⟩ := fromBytes (obs := obs) verified
  refine ⟨p,read,checked,fun a b pos high => ?_⟩
  have paths := safe a b pos high
  let S := Pair.invariant (accepts obs a 6) (accepts obs b 5) obs
  let D := Pair.driver (job a 6) (job b 5) obs
  have cost : paid D S (Pair.price (job a 6) (job b 5)) := Pair.sufficient
  exact ⟨paths,Tasks.Bound.terminates (q := Frame.task Pair.Pc.fork)
    (root := 0) (localBound (p := p) cost) paths⟩

#print axioms bounded
end Makoto.S1.HostReserve.VC.Scheduled.Gate
