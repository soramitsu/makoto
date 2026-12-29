import DataErasedNamed

/-! A local proof can introduce immutable snapshots before its steps.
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
  | some input => Named.check p f σ (σ.withGhosts f entry) site t input
  | none => do
    let inner ← go σ steps
    return inner.goals ++ [(inner.apply σ).raise site .assertion t]

def prove (p : Program) (f : Func) (entry : List (Option Term)) (go : Walk)
    (site : Nat) (t : Term) :
    List GhostStmt → Sym → Option (List Obligation)
  | ⟨.Let dst value,_,_⟩::steps,σ => do
    let n := σ.scope.base
    guard (t.low n)
    guard (σ.binders.all fun x => decide (x.role ≠ .version dst 0))
    let out ← Snapshot.capture p f dst value n (List.replicate f.locals.length 0) σ
    let next ← out.next
    prove p f entry go site t steps next
  | steps,σ => finalize p f entry go site t steps σ

variable {entry : List (Option Term)} {steps : List GhostStmt} {go : Walk} {site : Nat} {t : Term}
    {gs : List Obligation} {total : Bool}

theorem proved (ih : Proved p f go)
    (ok : prove p f entry go site t steps σ = some gs)
    (sound : Sound p total gs) (h : Holds p f ℓ ρ σ s) : t.holds p ρ := by
  induction steps,σ using prove.induct generalizing ρ with
  | case1 dst value _ _ rest σ more =>
    simp only [prove,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
    obtain ⟨_,old,_,_,out,made,next,at',done⟩ := ok
    obtain ⟨_,τ,eq,u,agree,after⟩ :=
      Snapshot.learn made (Nat.le_refl _) (show Models p f ℓ σ.scope.base ρ σ s from ⟨ρ,.refl,h⟩)
    rw [at'] at eq
    cases eq
    exact (Term.sameHolds old agree).mpr (more next done after)
  | case2 =>
    simp only [prove] at ok
    unfold finalize at ok
    split at ok
    · exact Named.checked ok sound h
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨inner,made,rfl⟩ := ok
    have now := add h (ih made sound.left h)
    exact sound.right _ (.head _) (.inr (by simp [Sym.raise])) ρ now.fine now.facts

#print axioms proved
end Scoped
end Makoto.S1.Raw.Full.Goal.Erased
