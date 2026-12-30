import HostFlowDynamic
import HostFlowContracts

/-! Derive the host total-correctness condition from the invariant's
    tick bound alone. Even a deep caller need not bound its entire
    static call graph when each charged step buys at most one frame. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic
open Schema Raw Full Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {root : Origin}
    {slots : List Nat} {c z : Raw.Config Window} {m : Calls.State}
    {obs : Machine.Obs} {w : Effects.World} {n bound : Nat}
    {Q : Machine.Goal Window} {I : Continue Window} {s t : Machine.Memory obs}

theorem reached (duties : Duties slots root p f obs b false bound Q I)
    (inv : Inv slots.contains root p b c s.calls) (here : I c s.calls s.world)
    (path : Full.Live machine (Machine.engine obs) p f b n c s z t)
    (selected : selection p slots = true) : I z t.calls t.world := by
  induction path with
  | here => exact here
  | @more _ _ _ before _ d go _ ih =>
    have unspent := Full.unspent (.inl go.2.2.1)
    have fresh := advance (f := f) (closedCalls selected) inv unspent before.world before.tape
    have step := duties.step _ _ _ inv here unspent before.tape
    rw [go.1] at fresh step
    rcases fresh.2 with ⟨_,_,resume⟩ | ⟨returned,_⟩
    · simp only [localGoal,go.2.2.2] at step
      exact ih resume step
    rw [go.2.2.1] at returned
    contradiction

/-- The safety discharge already rules out every language fault.
    A rejection at a limit is also impossible. Reachability would
    contradict the bound on live ticks, frames or control transitions. -/
theorem total (selected : selection p slots = true)
    (duties : Duties slots root p f obs b false bound Q I)
    (inv : Inv slots.contains root p b c m) (here : I c m w)
    (start : c.saved.length ≤ c.ticks) (ticks : bound ≤ b.steps)
    (depth : bound < b.depth) (fuel : 10 * (bound - c.ticks) + Raw.charge c < n) :
    generate machine p f obs b false Q n c m w := by
  have safe : Duties slots root p f obs b true 0 Q I := ⟨by simp,duties.step⟩
  have safety := equivalent.mp (discharge (n := n) selected safe inv here (by simp))
  apply equivalent.mpr
  intro rs
  specialize safety rs
  cases run : Full.drive machine (Machine.engine obs) p f b n c ⟨m,w,rs⟩ with
  | success out =>
    rw [run] at safety
    exact safety
  | rejected why i count =>
    obtain ⟨k,z,t,path,still,rank,_,stop⟩ := rejection (advances (obs := obs) (closedCalls selected))
      inv w rs run
    have later := reached duties inv here path selected
    have time := duties.time rfl _ _ _ still later
    rcases stop with ⟨rfl,_,_⟩ | ⟨_,_,spent | ⟨error,free,bad⟩⟩
    · unfold Raw.rank at rank
      omega
    · have no : Full.spent machine b z = false := by
        unfold Full.spent
        split <;> simp [Nat.not_le.mpr (Nat.lt_of_lt_of_le time ticks)]
      have yes := spent.2
      rw [no] at yes
      contradiction
    · rcases error with named | ⟨_,zero,_⟩
      · have step := duties.step _ _ _ still later free t.tape
        rw [bad] at step
        exact (step named).elim
      have bound' := pathFrames path
      have positive := available still (by omega) (by omega)
      omega

#print axioms reached
#print axioms total
end Makoto.S1.HostLive.StaticFlow.Dynamic
