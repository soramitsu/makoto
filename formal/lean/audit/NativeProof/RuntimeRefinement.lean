import audit.NativeProof.RuntimeVerdict
import audit.NativeProof.RuntimeRefinementSource
import audit.NativeProof.HostWord
import audit.NativeProof.AxiomCheck

/-! The obligation that remains between the production interpreter and the source-matched
executable model.

`Calls` records the results of real calls of `int_run::call` in toolchain/interp as a relation
between the transported arguments and an observed result. It is not assumed to be a function: a
real execution may depend on the platform, on memory or on any history of the interpreter that
`np_audited` keeps between calls. `Host` is `np_kernel::check` over those results: the transport
is the lifted `build` (`host_matrix.sh`), and the conversion `verdict` is lifted from the end of
`np_audited::contradiction` by `runtime_refinement.sh`. `Refines` is the property the real calls
must have. It constrains only a returned `true`. The empty relation satisfies it, so it says
nothing about whether a real call accepts.

`refinement_suffices` is a sufficiency theorem for this modeled host: given `Refines`, the four
erased-program equations of the audited checker and a width-compatible integer assignment,
every accepted result refutes that assignment for the original signed rows. For the fixed
audited program the four equations are the existing generated theorems `programErasure`
(`kernel_model/src/model.mkt`) with `exactMatrix`, `exactAdder`, `exactProduct` and `exactComparator`
(`core_witness.sh`), and `inMemory` (`core_memory.sh`) identifies the in-memory program.

`host_call` compares the source with these facts: the functions listed in
`host_call/reviewed.txt` have the reviewed text apart from the expressions that are lifted into
the models. The driver resets the interpreter before every call and prepares one frame from the
three transported arguments. In all modules that `np_kernel` reaches, the only writes to the
settings of an interpreter are the reset of its watched frame and the driver's choice to check no
contracts, so its two limits are those of a new interpreter. `HostWord` proves that the word
operations of the production interpreter have the results of the word model for every pair of
words. `runtime_refinement.sh` also runs the driver with the audited program on recorded calls,
at their exact step counts and one step below. These checks do not establish that `Refines`
holds: the correspondence between the reviewed functions and the frame model is a review, not a
theorem. The remaining obligation is `Refines` for the relation of every real execution that
returns.

Until revision 48cecfbf this module described the Rust interpreter in crates/makoto-interp and
`kernel::check` in crates/kamotsu. The theorems are the same. -/
namespace NativeProof.RuntimeRefinement
open RuntimeVerdict RuntimeMachine HostMatrixSource CoreExec RuntimeTrace

/-- The results of real calls of `int_run::call`: `calls cells weights cols o` holds when some
real execution of the call on the transported cell words, weight words and column count
produced `o`. `.error` stands for a call that ended without an outcome, such as one whose
arguments `int_run::prepare` refused. -/
abbrev Calls := List Nat → List Nat → Nat → Except Unit Outcome → Prop

/-- The results `np_kernel::check` can produce when its interpreter call produces results in
`calls`. -/
def Host (calls : Calls) (rows : List (List Coeff)) (ws : List Weight) (result : Except Unit Bool) : Prop :=
  match build rows ws with
  | .reject => result = .ok false
  | .limit => result = .error ()
  | .invoke cells weights cols => ∃ o, calls cells weights cols o ∧ result = o.bind verdict

/-- Every real result `Returned(Bool(true))` is reproduced by a successful typed execution of
the same call at some finite step, depth and evaluator budget. Other results are
unconstrained. -/
def Refines (p : Program) (id : Nat) (calls : Calls) : Prop :=
  ∀ cells weights cols, calls cells weights cols (.ok (.returned (.bool true))) →
    ∃ height depth gas r,
      invoke p height depth gas id [.words cells, .words weights, .number .size cols] none = some r ∧
        r.verdict = true

/-- The host returns `Ok(true)` exactly for the interpreter result `Returned(Bool(true))`;
every other result, including an interpreter error, gives `Ok(false)` or an error. -/
theorem accepting (o : Except Unit Outcome) :
    o.bind verdict = .ok true ↔ o = .ok (.returned (.bool true)) := by
  cases o with
  | error e => simp [Except.bind]
  | ok o =>
    cases o with
    | returned v =>
      cases v with
      | bool b => cases b <;> simp [verdict, Except.bind]
      | other => simp [verdict, Except.bind]
    | fault | limit | inconclusive => simp [verdict, Except.bind]

/-- Missing verdicts are diagnostic errors. Even a Boolean rejection
requires the interpreter to have returned a Boolean. -/
theorem missing_verdict :
    verdict .fault = .error () ∧ verdict .limit = .error () ∧
    verdict .inconclusive = .error () ∧ verdict (.returned .other) = .error () :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Sufficiency for the modeled host. If every real accepting call is reproduced by the typed
model, the audited program's erased functions are the verified Core functions, and the
assignment has a value for every column of every row, then a host result `Ok(true)` refutes
the assignment for the original signed rows. -/
theorem refinement_suffices (p : Program) (id aid pid gid : Nat)
    (entry : erased p id = some (Matrix.compiled aid pid gid)) (adder : erased p aid = some Addition.compiled)
    (product : erased p pid = some (Product.compiled aid)) (cmp : erased p gid = some Comparison.compiled)
    (calls : Calls) (refines : Refines p id calls)
    (rows : List (List Coeff)) (ws : List Weight) (xs : List Int)
    (width : ∀ r ∈ rows, r.length = xs.length + 1)
    (accepted : Host calls rows ws (.ok true)) :
    ¬ (∀ r ∈ rows, 0 ≤ value (HostMatrix.sourceRow r) xs) := by
  cases called : build rows ws with
  | reject => simp [Host, called] at accepted
  | limit => simp [Host, called] at accepted
  | invoke cells weights cols =>
    simp only [Host, called] at accepted
    obtain ⟨o, observed, result⟩ := accepted
    have yes : o = .ok (.returned (.bool true)) := (accepting o).1 result.symm
    subst yes
    obtain ⟨height, depth, gas, r, computed, verdict⟩ := refines cells weights cols observed
    apply RuntimeVerdict.sound p height depth gas id aid pid gid entry adder product cmp rows ws xs width
    simp [RuntimeVerdict.check, called, computed, verdict]

/-- The obligation depends only on which calls can return `true`. -/
theorem rejections_irrelevant (p : Program) (id : Nat) (c₁ c₂ : Calls)
    (same : ∀ c w n, c₁ c w n (.ok (.returned (.bool true))) ↔ c₂ c w n (.ok (.returned (.bool true)))) :
    Refines p id c₁ ↔ Refines p id c₂ :=
  ⟨fun h c w n yes => h c w n ((same c w n).2 yes), fun h c w n yes => h c w n ((same c w n).1 yes)⟩

/-- An interpreter that never returns `true` meets the obligation, so it is no evidence that
any call accepts. -/
theorem never_true_refines (p : Program) (id : Nat) (calls : Calls)
    (never : ∀ c w n, ¬ calls c w n (.ok (.returned (.bool true)))) : Refines p id calls :=
  fun c w n yes => absurd yes (never c w n)

/-- The executable model, read as a deterministic interpreter. -/
def modelRun (p : Program) (height depth gas id : Nat) : Calls := fun cells weights cols o =>
  o = match invoke p height depth gas id [.words cells, .words weights, .number .size cols] none with
    | some r => .ok (.returned (.bool r.verdict))
    | none => .error ()

/-- The obligation is consistent: the model meets it. -/
theorem model_refines (p : Program) (height depth gas id : Nat) :
    Refines p id (modelRun p height depth gas id) := by
  intro cells weights cols yes
  refine ⟨height, depth, gas, ?_⟩
  cases computed : invoke p height depth gas id [.words cells, .words weights, .number .size cols] none with
  | none => simp [modelRun, computed] at yes
  | some r =>
    simp only [modelRun, computed, Except.ok.injEq, Outcome.returned.injEq, RValue.bool.injEq] at yes
    exact ⟨r, rfl, yes.symm⟩

/-- The model host at the production limits accepts only where `RuntimeVerdict.defaultCheck`
accepts. -/
theorem model_host (p : Program) (id : Nat) (rows : List (List Coeff)) (ws : List Weight)
    (accepted : Host (modelRun p (2*RuntimeEntry.maxSteps+1) RuntimeEntry.maxDepth RuntimeEntry.maxSteps id)
      rows ws (.ok true)) :
    RuntimeVerdict.defaultCheck p id rows ws = some true := by
  cases called : build rows ws with
  | reject => simp [Host, called] at accepted
  | limit => simp [Host, called] at accepted
  | invoke cells weights cols =>
    simp only [Host, called] at accepted
    obtain ⟨o, observed, result⟩ := accepted
    have yes : o = .ok (.returned (.bool true)) := (accepting o).1 result.symm
    subst yes
    cases direct : invoke p (2*RuntimeEntry.maxSteps+1) RuntimeEntry.maxDepth RuntimeEntry.maxSteps id
        [.words cells, .words weights, .number .size cols] none with
    | none => simp [modelRun, direct] at observed
    | some r' =>
      simp only [modelRun, direct, Except.ok.injEq, Outcome.returned.injEq, RValue.bool.injEq] at observed
      simp [RuntimeVerdict.defaultCheck, RuntimeVerdict.check, called, direct, observed]

run_cmd do
  checkNativeProofAxioms ``accepting
  checkNativeProofAxioms ``missing_verdict
  checkNativeProofAxioms ``refinement_suffices
  checkNativeProofAxioms ``rejections_irrelevant
  checkNativeProofAxioms ``never_true_refines
  checkNativeProofAxioms ``model_refines
  checkNativeProofAxioms ``model_host

end NativeProof.RuntimeRefinement
