import audit.NativeProof.AxiomCheck

/-! The symbolic call rule in `ukehi/src/symex/symbolic_models.rs`.

`C` is a valuation of caller variables and `W` supplies fresh, private
binders. Caller premises, guards and claims use only `C`. The return-path
simulation and the common pure interpretation of completed calls are
premises. This file does not prove Core normalization, the interpreter or
the extraction of paths from a function body. -/
namespace NativeProof.SymbolicModels

variable {T V H C W : Type} [DecidableEq T]

/-- Pairwise equalities omit syntactically identical terms. -/
def Equations (eval : T → V) (left right : List T) : Prop :=
  ∀ pair ∈ (left.zip right).filter (fun pair => decide (pair.1 ≠ pair.2)),
    eval pair.1 = eval pair.2

theorem equations_iff (eval : T → V) (left right : List T) (arity : left.length = right.length) :
    Equations eval left right ↔ left.map eval = right.map eval := by
  induction left generalizing right with
  | nil => cases right <;> simp_all [Equations]
  | cons x xs ih =>
    cases right with
    | nil => simp at arity
    | cons y ys =>
      have tail := ih ys (by simpa using arity)
      simp [Equations] at tail
      unfold Equations
      by_cases h : x = y <;> simp [h, tail]

/-- Two calls of the same pure model which completed on this path.
Each input tuple is taken before write-back. Each output tuple contains
the optional return followed by every final mutable referent in order. -/
theorem congruence (eval : T → V) (model : List V → Option (List V))
    (args₁ args₂ out₁ out₂ : List T) (arity : args₁.length = args₂.length)
    (first : model (args₁.map eval) = some (out₁.map eval))
    (second : model (args₂.map eval) = some (out₂.map eval))
    (guard : Equations eval args₁ args₂) : Equations eval out₁ out₂ := by
  rw [(equations_iff _ _ _ arity).mp guard, second] at first
  have same := Option.some.inj first.symm
  exact (equations_iff _ _ _ (by simpa using congrArg List.length same)).mpr same

structure Exit (T H : Type) where
  facts : List H
  outputs : List T

/-- A disjunction of conjunctions. All output equalities use a single
exit, including when several return paths are feasible. -/
def Summary (paths : List (Exit T H)) (outputs : List T) (eval : T → V) (holds : H → Prop) : Prop :=
  ∃ path ∈ paths, (∀ h ∈ path.facts, holds h) ∧
    outputs.length = path.outputs.length ∧ Equations eval outputs path.outputs

theorem summary_iff (paths : List (Exit T H)) (outputs : List T) (eval : T → V) (holds : H → Prop) :
    Summary paths outputs eval holds ↔
      ∃ path ∈ paths, (∀ h ∈ path.facts, holds h) ∧ outputs.map eval = path.outputs.map eval := by
  constructor
  · rintro ⟨path, member, facts, arity, eqs⟩
    exact ⟨path, member, facts, (equations_iff _ _ _ arity).mp eqs⟩
  · rintro ⟨path, member, facts, same⟩
    have arity : outputs.length = path.outputs.length := by simpa using congrArg List.length same
    exact ⟨path, member, facts, arity, (equations_iff _ _ _ arity).mpr same⟩

/-- For each reached caller state, only the path actually taken must
supply a valuation of the fresh binders. Variables unique to an untaken
arm may take arbitrary values. When the guard is false no call is needed. -/
theorem symbolic_caller [Nonempty W] (paths : List (Exit T H)) (outputs : List T)
    (eval : C → W → T → V) (holds : C → W → H → Prop)
    (reachable ordinary guard claim : C → Prop)
    (simulate : ∀ c, reachable c → guard c → ∃ w, ∃ path ∈ paths,
      (∀ h ∈ path.facts, holds c w h) ∧ outputs.map (eval c w) = path.outputs.map (eval c w))
    (proof : ∀ c w, ordinary c → (guard c → Summary paths outputs (eval c w) (holds c w)) → claim c)
    (c : C) (reached : reachable c) (before : ordinary c) : claim c := by
  by_cases active : guard c
  · obtain ⟨w, exit⟩ := simulate c reached active
    exact proof c w before fun _ => (summary_iff _ _ _ _).mpr exit
  · obtain ⟨w⟩ := ‹Nonempty W›
    exact proof c w before fun h => (active h).elim

/-- An ordinary selector removes marked premises and their binders.
For each unmarked premise the valuation of private binders is immaterial. -/
theorem erasure (premises : List (Bool × (C → W → Prop))) (claim : C → Prop) (initial : W)
    (fresh : ∀ h ∈ premises, h.1 = false → ∀ c w, h.2 c w → h.2 c initial)
    (proof : ∀ c, (∀ h ∈ premises.filter (fun h => !h.1), h.2 c initial) → claim c)
    (c : C) (w : W) (before : ∀ h ∈ premises, h.2 c w) : claim c := by
  apply proof
  intro h mem
  obtain ⟨present, ordinary⟩ := List.mem_filter.mp mem
  exact fresh h present (by simpa using ordinary) c w (before h present)

/-- The first return and the second mutable value cannot be mixed. -/
theorem no_mixed_outputs :
    ¬ Summary ([⟨[], [9,17]⟩, ⟨[], [1,2]⟩] : List (Exit Nat Unit)) [9,2] id (fun _ => True) := by
  simp [summary_iff]

end NativeProof.SymbolicModels

run_cmd
  checkNativeProofAxioms `NativeProof.SymbolicModels.equations_iff
  checkNativeProofAxioms `NativeProof.SymbolicModels.congruence
  checkNativeProofAxioms `NativeProof.SymbolicModels.summary_iff
  checkNativeProofAxioms `NativeProof.SymbolicModels.symbolic_caller
  checkNativeProofAxioms `NativeProof.SymbolicModels.erasure
  checkNativeProofAxioms `NativeProof.SymbolicModels.no_mixed_outputs
