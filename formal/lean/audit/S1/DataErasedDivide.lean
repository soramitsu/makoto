import DataErasedReserved
import DataErasedTableEqual

/-! Definedness of arithmetic in immutable proof declarations.
    Check each question before using the facts contributed by that
    declaration. Equality chains can carry a positive denominator
    across names, including a local in an assertion proof. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Divisor
open Schema Interleaved.Table
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

variable {p : Program} {f : Func} {σ : Sym} {value : Spec} {o : Out}
    {entry : List (Option Term)} {vers : List Nat} {site dst n : Nat}

/-- The side conditions use the incoming scope. The destination
    equality and well-formedness facts belong to the next state. -/
theorem emitted (supported : Binding.supported value.ty = true)
    (ok : Snapshot.capture p f entry site dst value n vers σ = some o) :
    ∃ ds, defined p (Binding.environment f entry σ) σ.scope value = some ds ∧
      o.goals = σ.duties (some site) ds := by
  simp only [Snapshot.capture,supported,Bool.or_true,if_true,Option.bind_eq_bind,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,ds,duties,⟨_,_⟩,_,rfl⟩ := ok
  exact ⟨ds,duties,rfl⟩

def positive (facts : List Term) (t : Term) : Bool :=
  (facts.foldl Interleaved.Table.extend [t]).any fun x =>
    decide (Term.bin .gt x (.int 0) ∈ facts) ||
      match x with
      | .int k => decide (0 < k)
      | _ => false

def accepts (g : Obligation) : Bool :=
  decideGoal g || match g.claim with
  | .bin .ne x (.int 0) | .bin .gt x (.int 0) | .bin .ge x (.int 1) => positive g.hyps x
  | _ => false

def verify (bs : List UInt8) (level : Nat → Nat) (fuel : Nat) : Option (Program × Rows) := do
  let (p,rows) ← Reserved.assemble bs level fuel
  guard (rows.all (fun item => item.2.all accepts))
  return (p,rows)

variable [Meaning] {g : Obligation} {facts : List Term} {t : Term} {ρ : Valuation}
    {bs : List UInt8} {level : Nat → Nat} {fuel : Nat} {rows : Rows}

theorem above (ok : positive facts t = true) (good : ∀ h ∈ facts, h.holds p ρ) :
    0 < (t.val p ρ).num := by
  obtain ⟨x,member,found⟩ := List.any_eq_true.mp ok
  have eq := connected (known := [t]) (v := t.val p ρ) (by simp) good x member
  rw [← eq]
  rcases (Bool.or_eq_true _ _).mp found with pos|lit
  · simpa using good _ (of_decide_eq_true pos)
  split at lit <;> try contradiction
  exact of_decide_eq_true lit

theorem proved (ok : accepts g = true) : g.Valid p := by
  rcases (Bool.or_eq_true _ _).mp ok with simple|other
  · exact decided simple
  intro ρ _ good
  split at other <;> try contradiction
  all_goals
    rename_i x eq
    have pos := above other good
    rw [eq]
    simp
  · intro same
    simp [same] at pos
  · exact pos
  · omega

theorem verified (ok : verify bs level fuel = some (p,rows)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ Reserved.source p fuel = some rows ∧
      All p rows ∧ Package.Correct (Binding.runtime p) := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨p,rows⟩,made,_,every,rfl,rfl⟩ := ok
  obtain ⟨unique,_,raw,checked,_,version⟩ := Reserved.prepared made
  have valid : ∀ q, All q rows := fun _ _ inside _ member =>
    proved (List.all_eq_true.mp (List.all_eq_true.mp every _ inside) _ member)
  exact ⟨unique,raw,valid _,packageCorrect (Calls.sureWithLend true) checked version (valid _)⟩

theorem executes (ok : verify bs level fuel = some (p,rows)) {code : Block} {i : Nat}
    {args : List Value} (idx : p.fns[i]? = some f) (body : f.body = some code)
    (good : Static.Admissible p f args) (pre : Requires p f args)
    (input : Calls.Oracle) : Reserved.Runs p f i code args input := by
  obtain ⟨_,_,_,correct⟩ := verified ok
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨_,_⟩,made,_,_,rfl,rfl⟩ := ok
  exact Reserved.transfer made correct idx body good pre input

#print axioms executes
#print axioms emitted
#print axioms above
#print axioms proved
#print axioms verified
end Makoto.S1.Raw.Full.Goal.Erased.Divisor
