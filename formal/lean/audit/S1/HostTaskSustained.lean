import HostTaskCheckpoint

/-! The invariant supports every finite prefix, including a prefix
    taking more steps than any single segment. No fairness or eventual
    return is required. Any return still has to satisfy the result test. -/
namespace Makoto.S1.Tasks.Selection.Terminal.Search.Renew
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {Q V F : Type} {m : Machine Q V F} {b : Answers Q V F}
    {x y : State Q V F} {r : Pool Q V} {n : Nat} {test : V → Bool} {cut : Pool Q V → Bool}


variable [DecidableEq V]

def Safe (m : Machine Q V F) (test : V → Bool) (x : State Q V F) : Prop :=
  Bounded x ∧ ((∃ v, x = .exit v ∧ test v = true) ∨ ∃ y, Step m x y)

theorem valid (exact : Exact m b) (ready : Ready m b test cut x) : Safe m test x := by
  obtain ⟨finite,k,pass⟩ := ready
  refine ⟨finite,?_⟩
  cases x with
  | fault => simp [segment] at pass
  | exit v => exact .inl ⟨v,rfl,Option.some.inj pass⟩
  | running r => exact .inr (branches exact finite pass).1

theorem allPrefixes {i : Tag} {q : Q} (exact : Exact m b) (closed : Closed m b test cut)
    (first : segment m b test cut n (initial i q) = some true)
    (path : Reachable m (initial i q) y) : Safe m test y :=
  valid exact (sustained exact closed (renew closed (start i q) first) path)

theorem faultFree {why : F} (safe : Safe m test x) : x ≠ .fault why := by
  rintro rfl
  rcases safe.2 with ⟨_,bad,_⟩|⟨_,step⟩
  · contradiction
  cases step

theorem returns {v : V} (safe : Safe m test (.exit v)) : test v = true := by
  rcases safe.2 with ⟨z,eq,ok⟩|⟨_,step⟩
  · cases eq; exact ok
  cases step

omit [DecidableEq V] in
theorem decline : segment m b test (fun _ => false) n = judge m b test n := by
  induction n with
  | zero => funext s; cases s <;> rfl
  | succ n ih =>
    funext s
    cases s with
    | running => simp only [segment,judge,ih]
    | fault | exit => rfl

omit [DecidableEq V] in
theorem noCuts : Closed m b test (fun _ => false) := by
  intro _ _ h
  contradiction

#print axioms valid
#print axioms allPrefixes
#print axioms faultFree
#print axioms returns
#print axioms decline
#print axioms noCuts
end Makoto.S1.Tasks.Selection.Terminal.Search.Renew
