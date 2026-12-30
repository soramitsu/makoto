import HostTaskCoverageFault

/-! Compare two scheduler implementations on the very same task pools.
    An extension can replace a limit dispatch only. Lock results and
    faults, host answers, cell updates and fork choices are preserved. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


variable {m k l : Driver obs} {r : Pool obs} {x y z : PoolState obs}
    {tag : Tasks.Tag} {a : Action obs} {q : Node obs}

structure Extends (m k : Driver obs) : Prop where
  arithmetic : m.wrap = k.wrap
  keep : ∀ q, m.dispatch q ≠ .fault .limit → k.dispatch q = m.dispatch q

theorem Extends.identity (m : Driver obs) : Extends m m :=
  ⟨rfl,fun _ _ => rfl⟩

theorem Extends.chain (first : Extends m k) (later : Extends k l) : Extends m l := by
  refine ⟨first.arithmetic.trans later.arithmetic,?_⟩
  intro q ok
  have eq := first.keep q ok
  exact (later.keep q (eq.symm ▸ ok : k.dispatch q ≠ .fault .limit)).trans eq

theorem transfer (eq : m.wrap = k.wrap) (go : Tasks.Fire m r i tag a y) :
    Tasks.Fire k r i tag a y := by
  cases go with
  | next => exact .next
  | host ok => exact .host ok
  | fault => exact .fault
  | exit main => exact .exit main
  | finish worker => exact .finish worker
  | spawnNo => exact .spawnNo
  | spawnYes => exact .spawnYes
  | join done => exact .join done
  | newCell => exact .newCell
  | intoInner found => exact .intoInner found
  | withLock found ran => exact .withLock found ran
  | lockFault found ran => exact .lockFault found ran
  | atomic found => rw [eq]; exact .atomic found

theorem Extends.step (h : Extends m k) (go : Tasks.Step m x y) (ok : y ≠ .fault .limit) :
    Tasks.Step k x y := by
  cases go with
  | @schedule r i t q out live fire =>
    have clear : m.dispatch q ≠ .fault .limit := by
      intro stop
      rw [stop] at fire
      cases fire
      exact ok rfl
    apply Tasks.Step.schedule live
    rw [h.keep q clear]
    exact transfer h.arithmetic fire

theorem Extends.path (h : Extends m k) (ran : Tasks.Reachable m x y)
    (ok : y ≠ .fault .limit) : Tasks.Reachable k x y := by
  induction ran with
  | refl => exact .refl
  | step prior go ih => exact .step (ih (by cases go; simp)) (h.step go ok)


#print axioms Extends.identity
#print axioms Extends.chain
#print axioms transfer
#print axioms Extends.step
#print axioms Extends.path
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
