import HostCellContinuousTime
import HostCellRunThreshold

/-! Recover the worker clock from a successful mutex call itself.
    No invariant on the old payload or on the allocation oracle is
    needed to account for the ticks spent by the callback. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {q v : Start} {m : Mutex.Machine}
    {r t u : Table} {i tag j n : Nat}

open Nested.After.PostCount (allowance)

theorem callback {args : List Raw.Full.Value} {o : Calls.Good}
    (done : Calls.enter p 13 args b n = .success o) : o.state.ticks ≤ b.steps := by
  obtain ⟨_,c,_,_,⟨_,_,start,_,_⟩,correct,_⟩ := Calls.ensured done
  have zero : c.ticks = 0 := by
    simp only [Raw.beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at start
    obtain ⟨_,_,_,_,rfl⟩ := start
    rfl
  exact Raw.returnedBound (by rw [zero];exact Nat.zero_le _) correct.2.1

theorem payment {d : Lock} {old new fee : EchoLock.V} {o : Tasks.Oracle}
    (found : inspect p b n q = some d)
    (paid : (call p b d).body old o (.ok (new,fee))) :
    let stop := ((call p b d).resume fee).ctrl.ticks
    q.ctrl.ticks < stop ∧ stop ≤ b.steps := by
  change pay p (allowance b d.node) d.request old = .ok (new,fee) at paid
  unfold pay at paid
  split at paid <;> try contradiction
  rename_i result ran
  split at paid <;> try contradiction
  cases paid
  have charge := callback ran
  have got := reached found
  obtain ⟨_,_,walk⟩ := got.path
  have before := Rounds.elapsed walk.live
  have elapsed : (back d result.state.ticks).ctrl.ticks =
      d.node.ctrl.ticks + 1 + result.state.ticks := by
    change d.parent.ticks + _ = _
    rw [got.clock]
  have enough := got.time
  simp only [allowance] at enough charge
  dsimp only
  rw [resumes,elapsed]
  omega

#print axioms callback
#print axioms payment

/-! Every completed worker dispatch pays for the elapsed Core path.
    This holds at any slot, for the payload actually read at firing,
    even with a different listener clock and atomic update function. -/
def Paid (b : Raw.Budget) (i tag start : Nat) (t : Table) : Prop :=
  (∃ v, t.tasks.read i = some (.live tag v) ∧
    start < v.ctrl.ticks ∧ v.ctrl.ticks ≤ b.steps) ∨
  (t.tasks.read i = some (.done tag Raw.Full.unit) ∧ start + 7 ≤ b.steps)

theorem lockStep (fire : Tasks.Fire m r i tag (dispatch p b n q) (.running t)) :
    Paid b i tag q.ctrl.ticks t := by
  unfold dispatch at fire
  split at fire <;> try cases fire <;> done
  rename_i d found
  cases fire with
  | withLock _ paid =>
    refine .inl ⟨_,?_,payment found paid⟩
    simp [Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put]

theorem increment {d : Counter} (look : counter p b n q = some d)
    (fire : Tasks.Fire m r i tag (.atomic 2 3 (EchoCounter.op .service d.k)) (.running t)) :
    Paid b i tag q.ctrl.ticks t := by
  obtain ⟨_,_,_,_,_,_,_,_,path,_,_,_,_,_,_,_,time,bound⟩ := located look
  have before := Rounds.elapsed path.live
  cases fire with
  | @atomic _ _ _ old _ =>
    refine .inl ⟨d.k 35 old,?_,?_⟩
    · simp [Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put]
      rfl
    change q.ctrl.ticks < d.after.ticks ∧ d.after.ticks ≤ b.steps
    omega

theorem turn (fire : Tasks.Fire m r i tag (Rounds.action p b q) (.running t)) :
    Paid b i tag q.ctrl.ticks t := by
  unfold Rounds.action at fire
  split at fire
  · exact lockStep fire
  · split at fire
    · rename_i _ look
      exact increment look fire
    cases fire
  · split at fire
    · rename_i finish
      obtain ⟨_,ran⟩ := Option.isSome_iff_exists.mp finish
      obtain ⟨_,_,clock,within,_⟩ := returned ran
      cases fire with
      | finish =>
        exact .inr ⟨by simp [Tasks.Table.put],by omega⟩
    cases fire
  cases fire

#print axioms lockStep
#print axioms increment
#print axioms turn

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
