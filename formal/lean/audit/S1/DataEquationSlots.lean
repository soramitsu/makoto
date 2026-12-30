import DataCompoundClosed

/-! Associate original parameter slots with their actual terms.
    No renumbering, argument order assumption or distinctness premise. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

def listArgs : Term → Option (List Term)
  | .nil => some []
  | .cons t rest => do return t :: (← listArgs rest)
  | _ => none

def slots (f : SpecFn) (xs : List Term) : List (Option Term) :=
  (List.range f.locals.length).map fun j => (f.params.zip xs).lookup j

def bindings (f : SpecFn) (xs : List Term) : Env :=
  ⟨slots f xs, slots f xs, none, []⟩

variable {p : Program} [m : Meaning] {t : Term} {xs : List Term}

omit m in
theorem chained (ok : listArgs t = some xs) : t = chain xs := by
  induction t using listArgs.induct generalizing xs with
  | case1 => cases ok; rfl
  | case2 a rest ih =>
    simp only [listArgs,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,read,rfl⟩ := ok
    rw [ih read]; rfl
  | case3 => simp_all [listArgs]

theorem zipped (keys : List Nat) (xs : List Term) (ρ : Valuation) (j : Nat) :
    (keys.zip (xs.map (·.val p ρ))).lookup j =
      ((keys.zip xs).lookup j).map (·.val p ρ) := by
  induction keys generalizing xs with
  | nil => simp
  | cons a rest ih =>
    cases xs with
    | nil => simp
    | cons b ys =>
      simp only [List.map_cons,List.zip_cons_cons,List.lookup_cons]
      split
      · rfl
      · exact ih _

theorem suppliedAt (ρ : Valuation) (f : SpecFn) {j : Nat}
    (ok : (slots f xs)[j]? = some (some t)) :
    t.val p ρ = (View.given f (xs.map (·.val p ρ))).cur j := by
  simp only [slots,List.getElem?_map,Option.map_eq_some_iff] at ok
  obtain ⟨k,atKey,read⟩ := ok
  have same : k = j := by
    obtain ⟨lt,h⟩ := List.getElem?_eq_some_iff.mp atKey
    simpa using h.symm
  subst k
  simp [View.given,zipped,read]

theorem environment (ρ : Valuation) (f : SpecFn) (xs : List Term) :
    Shows p ρ (bindings f xs) (View.given f (xs.map (·.val p ρ))) :=
  ⟨fun _ _ => suppliedAt ρ f,fun _ _ => suppliedAt ρ f,
    (fun _ bad => by cases bad),(fun _ _ bad => by cases bad)⟩

#print axioms chained
#print axioms zipped
#print axioms suppliedAt
#print axioms environment
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
