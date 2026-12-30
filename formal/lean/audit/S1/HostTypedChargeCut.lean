import HostTypedChargeRun

/-! Locate the first instruction the smaller clock cannot pay for.
    The common state contains the actual task table, all stacks,
    cells, lock stack and reply log. No replacement inputs are used. -/
namespace Makoto.S1.Cooperative.Network.Typed.Charge
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program}
    {b other : Raw.Budget} {c : Codes V} {s : System C V} {a : Answer V}
variable [DecidableEq V] {xs : List (Answer V)}

def Cut (cur : Raw.Cursor C) (p : Schema.Program) (b small : Raw.Budget)
    (c : Codes V) (s : System C V) (xs : List (Answer V)) : Prop :=
  ∃ pre a rest u, xs = pre ++ a :: rest ∧
    run cur p b c s pre = u ∧ run cur p small c s pre = u ∧
    u.pool.stop = .live ∧ u.pool.spent = small.steps ∧
    (tick cur p b c u a).pool.spent = small.steps + 1 ∧
    (tick cur p small c u a).pool.spent = small.steps + 1 ∧
    (tick cur p small c u a).pool.stop = .fault .steps ∧
    run cur p small c s xs = tick cur p small c u a

theorem cut (ok : (run cur p b c s xs).pool.stop ≠ .fault .steps)
    (depth : other.depth = b.depth) (start : s.pool.spent ≤ other.steps)
    (low : other.steps < (run cur p b c s xs).pool.spent) : Cut cur p b other c s xs := by
  induction xs generalizing s with
  | nil => exact False.elim (Nat.not_lt_of_ge start low)
  | cons a xs ih =>
    let u := tick cur p b c s a
    have active : s.pool.stop = .live := by
      apply Classical.byContradiction
      intro ended
      rw [Network.stopped _ _ _ _ _ _ ended] at low
      exact Nat.not_lt_of_ge start low
    have alive : u.pool.stop ≠ .fault .steps := by
      intro fault
      apply ok
      change (run cur p b c u xs).pool.stop = .fault .steps
      rw [Network.stopped _ _ _ _ _ _ (show u.pool.stop ≠ .live by simp [fault])]
      exact fault
    by_cases fits : u.pool.spent ≤ other.steps
    · have same : tick cur p other c s a = u :=
        ((turn cur p b c s a).2 alive).2 other depth fits
      obtain ⟨pre,next,rest,v,rfl,first,second,here,atLimit,big,small,fault,done⟩ :=
        ih (s := u) ok fits low
      refine ⟨a::pre,next,rest,v,rfl,first,?_,here,atLimit,big,small,fault,?_⟩
      · change run cur p other c (tick cur p other c s a) pre = v
        rwa [same]
      change run cur p other c (tick cur p other c s a) _ = _
      rwa [same]
    let v := tick cur p other c s a
    have paid : u.pool.spent = v.pool.spent ∧ u.pool.spent ≤ s.pool.spent + 1 :=
      charge cur p b other c s a
    have fault : v.pool.stop = .fault .steps := by
      apply Classical.byContradiction
      intro clean
      have upper : v.pool.spent ≤ max s.pool.spent other.steps :=
        ((turn cur p other c s a).2 clean).1
      omega
    refine ⟨[],a,xs,s,rfl,rfl,rfl,active,by omega,?_,?_,fault,?_⟩
    · change u.pool.spent = _
      omega
    · change v.pool.spent = _
      omega
    exact Network.stopped _ _ _ _ _ _ (show v.pool.stop ≠ .live by simp [fault])

#print axioms cut
end Makoto.S1.Cooperative.Network.Typed.Charge
