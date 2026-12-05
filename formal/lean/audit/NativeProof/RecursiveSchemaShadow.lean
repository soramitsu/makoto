import audit.NativeProof.RecursiveSchemaCorpus
import audit.NativeProof.RecursiveSchemaCheck

/-! The walk identifies a variable by its binder identity. Without the binder
check of `binder-scope.patch` it does not test that a quantifier, witness or
pattern binder differs from the enclosing binders. These terms reuse an
identity along one scope chain. The walk accepts them, the `Scoped` hypothesis
of the declaration theorem excludes them, and the first one has more than one
interpretation under the concrete model. The binder check rejects both, so
`accepts` holds for them exactly when the pinned Rust text lacks it
(`binderScope = false`). Validated Core and Ukehi's fresh identity allocation
did not produce such terms in the inspected construction; that is a reading of
the source, not a theorem. -/
namespace NativeProof.RecursiveSchemas
open Descent

def shadowName : Name := ⟨"m", "f"⟩

/-- `f n := let x := n - 1; if n ≥ 0 then (match n with | x => f x | _ => 0) else 0`
where the pattern binder carries the let binder's identity 2. The walk resolves
the pattern variable to the let value `n - 1`. -/
def shadowBody : Term :=
  .letE 2 (bin .sub (X 1) (I 1))
    (.cond none (bin .ge (X 1) (I 0))
      (.matchE (X 1) (.cons (some 2) (callT shadowName [X 2]) (.cons none (I 0) .nil)))
      (I 0))

theorem shadow_accepted :
    (walk ⟨shadowName, .scalar 0, (start [1]).2⟩ shadowBody 0 (start [1]).1).isSome = true := by
  decide

theorem shadow_unscoped : ¬Scoped [1] [1] shadowBody := by
  simp [shadowBody, Scoped, ScopedArms, Fresh, scopeVars, bin, X, I]

theorem shadow_binder_rejected : ancestorsB [1] [] shadowBody = false := by
  decide

theorem shadow_accepts : accepts shadowName (.scalar 0) [1] shadowBody = !binderScope := by
  decide

theorem shadow_not_unique (T : Name → List Val → Val) :
    ∃ g1 g2 : List Val → Val,
      (∀ a : List Val, a.length = 1 →
        g1 a = evalE shadowName T g1 (bindAll (fun _ => default) [1] a) shadowBody) ∧
      (∀ a : List Val, a.length = 1 →
        g2 a = evalE shadowName T g2 (bindAll (fun _ => default) [1] a) shadowBody) ∧
      g1 [.int 0] ≠ g2 [.int 0] := by
  have asInt_int : ∀ n : Int, (Val.int n).asInt = n := fun _ => rfl
  have eqn : ∀ (g : List Val → Val) (x : Val),
      evalE shadowName T g (bindAll (fun _ => default) [1] [x]) shadowBody =
        if 0 ≤ x.asInt then g [x] else .int 0 := by
    intro g x
    simp [evalE, evalT, evalArgs, evalArms, shadowBody, callT, toTerms, bin, I, X, bindAll, bindV, bindO,
      applyV, binopV, Val.holds, asInt_int]
  let g2 : List Val → Val := fun a => if 0 ≤ (a.headD default).asInt then .int 1 else .int 0
  refine ⟨fun _ => .int 0, g2, ?_, ?_, ?_⟩
  · intro a ha
    match a, ha with
    | [x], _ => rw [eqn]; split <;> rfl
  · intro a ha
    match a, ha with
    | [x], _ =>
      rw [eqn]
      by_cases h : 0 ≤ x.asInt
      · rw [if_pos h]
      · rw [if_neg h]; simp [g2, h]
  · simp [g2, asInt_int]

/-- For `f lo hi` with measure `hi - lo`:
`if lo ≤ hi then ∀ b, (if 0 < b then ∀ b, f lo (hi - b) = 0 else _) else _`, where
the inner quantifier carries the outer binder's identity 3. -/
def nestedBody (inner : Nat) : Term :=
  .cond none (bin .le (X 1) (X 2))
    (.quant 3 (.cond none (bin .lt (I 0) (X 3))
      (.quant inner (bin .eq (callT shadowName [X 1, bin .sub (X 2) (X inner)]) (I 0))) .leaf))
    .leaf

theorem nested_accepted :
    (walk ⟨shadowName, .interval 1 0, (start [1, 2]).2⟩ (nestedBody 3) 0 (start [1, 2]).1).isSome = true := by
  decide

theorem nested_unscoped : ¬Scoped [1, 2] [1, 2] (nestedBody 3) := by
  simp [nestedBody, Scoped, scopeVars, bin, X, I]

theorem nested_binder_rejected : ancestorsB [1, 2] [] (nestedBody 3) = false := by
  decide

theorem nested_accepts : accepts shadowName (.interval 1 0) [1, 2] (nestedBody 3) = !binderScope := by
  decide

/-- With a distinct inner identity the same shape is rejected. -/
theorem nested_distinct_rejected :
    (walk ⟨shadowName, .interval 1 0, (start [1, 2]).2⟩ (nestedBody 4) 0 (start [1, 2]).1).isSome = false := by
  decide

end NativeProof.RecursiveSchemas
