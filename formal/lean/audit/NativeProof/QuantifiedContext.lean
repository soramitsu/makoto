import audit.NativeProof.ContextSubstitution

namespace NativeProof.QuantifiedContext

open ContextSubstitution

abbrev Pred (α : Type) := Env α → Prop

structure Binding (α : Type) where
  id : Nat
  carrier : α → Prop

def Admissible (decls : List (Binding α)) (v : Env α) := ∀ b ∈ decls, b.carrier (v b.id)

def Agree (decls : List (Binding α)) (v w : Env α) := ∀ b ∈ decls, v b.id = w b.id

/-- The printer checks earlier hypotheses with precisely the active binders. -/
def ClosedIn (decls : List (Binding α)) (p : Pred α) :=
  ∀ v w, Agree decls v w → (p v ↔ p w)

def Valid (decls : List (Binding α)) (hyps : List (Pred α)) (goal : Pred α) :=
  ∀ v, Admissible decls v → (∀ p ∈ hyps, p v) → goal v

def universally (b : Binding α) (body : Pred α) : Pred α :=
  fun v => ∀ x, b.carrier x → body (ContextSubstitution.bind v b.id x)

theorem introduce_universal {decls : List (Binding α)} {hyps : List (Pred α)}
    (b : Binding α) (body : Pred α) (fresh : ∀ d ∈ decls, d.id ≠ b.id)
    (closed : ∀ p ∈ hyps, ClosedIn decls p)
    (proved : Valid (decls ++ [b]) hyps body) : Valid decls hyps (universally b body) := by
  intro v admiss assumptions x typed
  have same : Agree decls (ContextSubstitution.bind v b.id x) v := fun d hd => by simp [ContextSubstitution.bind, fresh d hd]
  apply proved (ContextSubstitution.bind v b.id x)
  · intro d member
    rcases List.mem_append.mp member with old | new
    · rw [same d old]
      exact admiss d old
    · have eq := List.mem_singleton.mp new
      subst d
      simpa [ContextSubstitution.bind] using typed
  · exact fun p hp => (closed p hp _ _ same).mpr (assumptions p hp)

theorem introduce_implication {decls : List (Binding α)} {hyps : List (Pred α)}
    (p q : Pred α) (proved : Valid decls (hyps ++ [p]) q) :
    Valid decls hyps (fun v => p v → q v) := by
  intro v admiss hyp ante
  apply proved v admiss
  intro h member
  rcases List.mem_append.mp member with before | here
  · exact hyp h before
  · exact List.mem_singleton.mp here ▸ ante

/-- Extend a checked prefix with one successful introduction. Size failures
yield no derivation. Arbitrary numbers and orders of the two rules compose. -/
inductive Opened (α : Type) : List (Binding α) → List (Pred α) → Pred α →
    List (Binding α) → List (Pred α) → Pred α → Prop
  | stop : Opened α ds hs c ds hs c
  | universal (fresh : ∀ d ∈ ds, d.id ≠ b.id) (closed : ∀ p ∈ hs, ClosedIn ds p)
      (tail : Opened α (ds ++ [b]) hs body ds' hs' c') :
      Opened α ds hs (universally b body) ds' hs' c'
  | implication (tail : Opened α ds (hs ++ [p]) body ds' hs' c') :
      Opened α ds hs (fun v => p v → body v) ds' hs' c'

theorem opened_sound {ds hs c ds' hs' c'} (steps : @Opened α ds hs c ds' hs' c')
    (solved : Valid ds' hs' c') : Valid ds hs c := by
  induction steps with
  | stop => exact solved
  | universal fresh closed _ ih => exact introduce_universal _ _ fresh closed (ih solved)
  | implication _ ih => exact introduce_implication _ _ (ih solved)

def assigned (v : Env α) (σ : Subst α) : Env α :=
  fun i => match σ i with | some term => eval v term | none => v i

/-- The accepted template contains no inner binder. Any proposed replacement
is read in the caller's environment and copied only once. -/
def instantiate (outer : Outer) (σ : Subst α) : Expr α → Option (Expr α)
  | .var k =>
    match σ k with
    | some term => some term
    | none => if outer k then some (.var k) else none
  | .const c => some (.const c)
  | .one op x => return .one op (← instantiate outer σ x)
  | .two op x y => return .two op (← instantiate outer σ x) (← instantiate outer σ y)
  | .binder .. | .keep .. => none

theorem simultaneous_sound (outer : Outer) (σ : Subst α) (v : Env α) (term result : Expr α)
    (done : instantiate outer σ term = some result) : eval v result = eval (assigned v σ) term := by
  induction term generalizing result with
  | var k =>
    cases found : σ k with
    | some x => simp [instantiate, found] at done; simp [← done, eval, assigned, found]
    | none =>
      cases ok : outer k <;> simp [instantiate, found, ok] at done
      simp [← done, eval, assigned, found]
  | const c => simp [instantiate] at done; simp [← done, eval]
  | one op x ih =>
    cases hx : instantiate outer σ x <;> simp [instantiate, hx] at done
    simp [← done, eval, ih _ hx]
  | two op x y ix iy =>
    cases hx : instantiate outer σ x <;> simp [instantiate, hx] at done
    cases hy : instantiate outer σ y <;> simp [hy] at done
    simp [← done, eval, ix _ hx, iy _ hy]
  | binder k op e ih => simp [instantiate] at done
  | keep p => simp [instantiate] at done

theorem instance_from_universal (outer : Outer) (σ : Subst α) (v : Env α)
    (term result : Expr α) (truth : α → Prop) (done : instantiate outer σ term = some result)
    (all : ∀ w : Env α, (∀ k, σ k = none → w k = v k) → truth (eval w term)) :
    truth (eval v result) := by
  rw [simultaneous_sound _ _ _ _ _ done]
  exact all _ (fun k h => by simp [assigned, h])

end NativeProof.QuantifiedContext
