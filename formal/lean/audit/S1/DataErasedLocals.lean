import DataErasedNamed

/-! A local proof can introduce immutable snapshots between steps.
    The fresh binders and their facts stay in that proof. Its conclusion
    is rendered in the outer context and checked again at the end. -/
namespace Makoto.S1.Raw.Full.Goal.Erased
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable [Meaning] {p : Program} {f : Func} {σ : Sym} {ℓ : Nat → Nat} {ρ : Valuation}
    {s : Store} {d : Added}

theorem add (h : Holds p f ℓ ρ σ s) (facts : ∀ t ∈ d.facts, t.holds p ρ) :
    Holds p f ℓ ρ (d.apply σ) s := by
  refine ⟨h.fine,?_,h.sim,h.shape,h.long⟩
  intro g mem
  rcases List.mem_append.mp mem with old|new
  · exact h.facts g old
  · exact facts g new

namespace Scoped

def finalize (p : Program) (f : Func) (entry : List (Option Term)) (go : Walk)
    (site : Nat) (t : Term) (steps : List GhostStmt) (σ : Sym) : Option (List Obligation) :=
  match Named.parse steps with
  | some input => Named.check p f σ (Binding.environment f entry σ) site t input
  | none => do
    let inner ← go σ steps
    return inner.goals ++ [(inner.apply σ).raise site .assertion t]

def prove (p : Program) (f : Func) (entry : List (Option Term)) (go : Walk)
    (site : Nat) (t : Term) : List GhostStmt → Sym → Option (List Obligation)
  | [],σ => finalize p f entry go site t [] σ
  | x::steps,σ => do
    match x.kind with
    | .Let dst value =>
      let n := σ.scope.base
      guard (t.low n)
      guard (σ.binders.all fun x => decide (x.role ≠ .version dst 0))
      let out ← Snapshot.capture p f entry x.site dst value n (List.replicate f.locals.length 0) σ
      let next ← out.next
      let rest ← prove p f entry go site t steps next
      return out.goals ++ rest
    | _ =>
      if steps.isEmpty then finalize p f entry go site t [x] σ
      else
        let first ← go σ [x]
        let tail ← prove p f entry go site t steps (first.apply σ)
        return first.goals ++ tail

variable {entry : List (Option Term)} {steps : List GhostStmt} {go : Walk} {site : Nat} {t : Term}
    {gs : List Obligation} {total : Bool}

theorem finalized (ih : Proved p f go)
    (ok : finalize p f entry go site t steps σ = some gs)
    (sound : Sound p total gs) (h : Holds p f ℓ ρ σ s) : t.holds p ρ := by
  unfold finalize at ok
  split at ok
  · exact Named.checked ok sound h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨inner,made,rfl⟩ := ok
  have now := add h (ih made sound.left h)
  exact sound.right _ (.head _) (.inr (by simp [Sym.raise])) ρ now.fine now.facts

theorem proved (ih : Proved p f go)
    (ok : prove p f entry go site t steps σ = some gs)
    (sound : Sound p total gs) (h : Holds p f ℓ ρ σ s) : t.holds p ρ := by
  induction steps generalizing σ ρ gs with
  | nil => exact finalized ih ok sound h
  | cons x rest more =>
    simp only [prove] at ok
    split at ok
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨_,old,_,_,out,made,next,at',_,done,rfl⟩ := ok
      obtain ⟨_,τ,eq,u,agree,after⟩ :=
        Snapshot.learn made (Nat.le_refl _) (show Models p f ℓ σ.scope.base ρ σ s from ⟨ρ,.refl,h⟩)
      rw [at'] at eq
      cases eq
      exact (Term.sameHolds old agree).mpr (more done sound.right after)
    · split at ok
      · exact finalized ih ok sound h
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨first,made,tail,done,rfl⟩ := ok
      exact more done sound.right (add h (ih made sound.left h))

#print axioms finalized
#print axioms proved
end Scoped
end Makoto.S1.Raw.Full.Goal.Erased
