import TaskBudget

/-! A local allowance plus scheduler safety and progress implies
    bounded termination under every choice of enabled transitions. -/
namespace Makoto.S1.Tasks.Bound
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {Q V F : Type} {m : Machine Q V F} {s : Spec Q V} {root tag : Tag}
  {pay : Q → Nat} {i n : Nat} {r : Pool Q V} {q : Q} {out : State Q V F}

variable [DecidableEq V]

def finishes (m : Machine Q V F) (test : V → Prop) : Nat → State Q V F → Prop
  | _,.exit v => test v
  | _,.fault _ => False
  | 0,.running _ => False
  | k+1,.running r => (∃ t, Step m (.running r) t) ∧
      ∀ t, Step m (.running r) t → finishes m test k t

theorem decreases {before : State Q V F} (cost : ranked m s pay)
    (valid : before.valid s root) (move : Step m before out) :
    remaining pay out < remaining pay before := by
  cases move with
  | schedule active ran =>
    have item := valid.tasks.2 _ _ active
    obtain ⟨pos,less⟩ := cost _ _ item.2.2
    exact fire active item.1.2 pos less ran

theorem terminates {R : Rights.RightsOf Q} (cost : ranked m s pay)
    (safe : ∀ out, Reachable m (initial root q) out →
      out.valid s root ∧ Rights.SafeProgress R m s root out) :
    finishes m (s.result root) (pay q) (initial root q) := by
  suffices ∀ n out, Reachable m (initial root q) out → remaining pay out ≤ n →
      finishes m (s.result root) n out from this _ _ .refl (Nat.le_of_eq initialCost)
  intro n
  induction n with
  | zero =>
    intro out reached le
    obtain ⟨valid,good⟩ := safe _ reached
    cases out with
    | exit => exact valid
    | fault => contradiction
    | running =>
      obtain ⟨t,moved⟩ := good.2.2
      have := decreases cost valid moved
      omega
  | succ n ih =>
    intro out reached le
    obtain ⟨valid,good⟩ := safe _ reached
    cases out with
    | exit => exact valid
    | fault => contradiction
    | running =>
      refine ⟨good.2.2,fun t moved => ih _ (.step reached moved) ?_⟩
      have := decreases cost valid moved
      omega

theorem reaches {test : V → Prop} (ok : finishes m test n out) :
    ∃ v, Reachable m out (.exit v) ∧ test v := by
  induction n generalizing out with
  | zero =>
    cases out with
    | exit => exact ⟨_,.refl,ok⟩
    | _ => contradiction
  | succ n ih =>
    cases out with
    | exit => exact ⟨_,.refl,ok⟩
    | fault => contradiction
    | running r =>
      obtain ⟨⟨t,move⟩,all⟩ := ok
      obtain ⟨v,rest,h⟩ := ih (all t move)
      have prepend : ∀ z, Reachable m t z → Reachable m (.running r) z := by
        intro z path
        induction path with
        | refl => exact .step .refl move
        | step _ step prev => exact .step prev step
      exact ⟨v,prepend _ rest,h⟩

#print axioms terminates
#print axioms reaches
end Makoto.S1.Tasks.Bound
