import HostTypedExitCost

/-! With all workers at their returns, table order and holes cannot
    change the exact remaining time. Completed workers are not counted.
    The listener itself contributes the last step. -/
namespace Makoto.S1.Tasks.Shutdown
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {Q V F : Type} [DecidableEq V] {m : Machine Q V F}
    {r u v : Pool Q V} {n k : Nat} {x : V} {f : F} {out : State Q V F}

def Ready (m : Machine Q V F) (r : Pool Q V) :=
  ∀ i t q, r.tasks.read i = some (.live t q) → ∃ x, m.dispatch q = .ret x

def live (r : Pool Q V) := sum (fun _ => 1) r

def Alone (r : Pool Q V) :=
  ∀ i t q, r.tasks.read i = some (.live t q) → i = mainId

variable {entry : Q} {tag : Tag}

theorem single (ok : Enabled m r x) (valid : r.tasks.Valid (fun _ _ => True))
    (idle : Alone r) : live r = 1 := by
  obtain ⟨t,q,root,_⟩ := main ok
  have aux (n : Nat) : Bound.total (fun _ => 1) r.tasks n = if mainId < n then 1 else 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Bound.total,ih]
      by_cases eq : n = mainId
      · subst n
        rw [root]
        rfl
      have zero : Bound.value (fun _ => 1) (r.tasks.read n) = 0 := by
        cases e : r.tasks.read n with
        | none => rfl
        | some z =>
          cases z with
          | done => rfl
          | live => exact False.elim (eq (idle _ _ _ e))
      rw [zero]
      by_cases before : mainId < n
      · simp only [if_pos before,if_pos (Nat.lt_succ_of_lt before)]
      · have notAfter : ¬(mainId < n + 1) := fun lt => eq
          (Nat.le_antisymm (Nat.le_of_not_gt before) (Nat.le_of_lt_succ lt))
        simp only [if_neg before,if_neg notAfter]
  exact (aux _).trans (if_pos (valid.2 _ _ root).1.2)

theorem retire (ready : Ready m r) (valid : r.tasks.Valid (fun _ _ => True)) (move : Other m r u) :
    Ready m u ∧ live r = live u + 1 := by
  obtain ⟨i,t,q,away,active,fire⟩ := move
  obtain ⟨v,returns⟩ := ready i t q active
  rw [returns] at fire
  cases fire with
  | finish _ =>
    constructor
    · intro j a z found
      by_cases eq : j = i
      · simp [Tasks.Table.put,eq] at found
      exact ready _ _ _ (by simpa [Tasks.Table.put,eq] using found)
    have total := Bound.inside (h := r.tasks) (pay := fun _ => 1) (x := some (.done t v))
      (valid.2 _ _ active).1.2
    rw [active] at total
    exact total.symm

theorem delayCost (ready : Ready m r) (fromStart : Reachable m (initial tag entry) (.running r))
    (path : Delay m n r u) : live r = n + live u := by
  induction path with
  | nil => simp
  | cons one _ ih =>
    obtain ⟨next,step⟩ := retire ready (Selection.Terminal.Search.bounded fromStart) one
    have later := ih next (.step fromStart (stepOf one))
    omega

theorem oneMore (ready : Ready m r) (busy : ¬Alone r) : ∃ u, Other m r u := by
  unfold Alone at busy
  obtain ⟨i,notAt⟩ := Classical.not_forall.mp busy
  obtain ⟨t,notAt⟩ := Classical.not_forall.mp notAt
  obtain ⟨q,notAt⟩ := Classical.not_forall.mp notAt
  have live := Classical.byContradiction (fun no => notAt (fun h => False.elim (no h)))
  obtain ⟨_,ret⟩ := ready _ _ _ live
  exact ⟨_,i,t,q,fun who => notAt (fun _ => who),live,by rw [ret]; exact .finish (fun who => notAt (fun _ => who))⟩

#print axioms single
#print axioms retire
#print axioms delayCost
#print axioms oneMore
end Makoto.S1.Tasks.Shutdown
