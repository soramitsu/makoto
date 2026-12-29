import DataErasedRename

/-! Compose proved obligations in order. A claim becomes available
    only when all its binders and hypotheses are already available.
    The last step must be a declaration conclusion. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Transfer
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6100000

def eligible (xs : List Var) (facts : List Term) (g : Obligation) : Bool :=
  g.binders.all (fun x => decide (x.name ∈ xs.map Var.name)) &&
    g.hyps.all (fun t => decide (t ∈ facts))

def extend (xs : List Var) : List Term → List Obligation → List Term
  | facts,[] => facts
  | facts,g::gs =>
    extend xs (if eligible xs facts g then g.claim :: facts else facts) gs

def conclusion (g : Obligation) := g.site.isNone && g.cls == .lemmaLaw

def required (goal g : Obligation) := g.site == goal.site && g.cls == .precondition

def enables (goal : Obligation) (pre declared : List Obligation) : Bool :=
  let facts := extend goal.binders goal.hyps (pre.filter (required goal))
  let body := extend goal.binders facts (declared.filter (!conclusion ·))
  declared.any fun g => conclusion g && decide (g.claim = goal.claim) &&
    eligible goal.binders body g

variable [Meaning] {ρ : Valuation} {p : Program} {xs : List Var}
    {facts : List Term} {g goal : Obligation} {gs pre declared : List Obligation}

def Bound (p : Program) (ρ : Valuation) (xs : List Var) :=
  ∀ x ∈ xs, Fit p false x.ty (ρ x.name)

def Facts (p : Program) (ρ : Valuation) (ts : List Term) :=
  ∀ t ∈ ts, t.holds p ρ

theorem useRow (ok : eligible xs facts g = true) (valid : g.Valid p)
    (bound : Bound p ρ xs) (hold : Facts p ρ facts) : g.claim.holds p ρ := by
  simp only [eligible,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  apply valid
  · intro x mem
    obtain ⟨y,there,same⟩ := List.mem_map.mp (ok.1 x mem)
    have ty : y.ty = x.ty := (Name.free.inj same).2
    rw [← same,← ty]
    exact bound y there
  · exact fun t mem => hold t (ok.2 t mem)

theorem forward (valid : ∀ g ∈ gs, g.Valid p) (bound : Bound p ρ xs)
    (hold : Facts p ρ facts) : Facts p ρ (extend xs facts gs) := by
  induction gs generalizing facts with
  | nil => exact hold
  | cons first rest ih =>
    rw [extend]
    apply ih (fun g mem => valid g (List.mem_cons_of_mem _ mem))
    split
    · rename_i ok
      intro t mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact useRow ok (valid _ List.mem_cons_self) bound hold
      · exact hold t old
    · exact hold

theorem enabled (ok : enables goal pre declared = true)
    (before : ∀ g ∈ pre, g.Valid p) (done : ∀ g ∈ declared, g.Valid p) : goal.Valid p := by
  intro ρ bound facts
  simp only [enables,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨g,mem,⟨_,same⟩,ready⟩ := ok
  rw [← same]
  apply useRow ready (done g mem) bound
  apply forward (fun g h => done _ (List.mem_filter.mp h).1) bound
  exact forward (fun g h => before _ (List.mem_filter.mp h).1) bound facts

#print axioms useRow
#print axioms forward
#print axioms enabled
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Transfer
