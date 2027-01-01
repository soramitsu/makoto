# Compiled visitor checks

From `formal/lean`, build the audit modules and run any of these commands.

```sh
bash audit/NativeProof/observer.sh prefix_source
bash audit/NativeProof/observer.sh scalar_dag
lake env bash audit/NativeProof/observer.sh direct_receipt_controls
lake env bash audit/NativeProof/observer.sh affine_atom --cases
lake env bash audit/NativeProof/observer.sh mixed_integer
lake env bash audit/NativeProof/observer.sh boolean_traversal --mutations
lake env bash audit/NativeProof/observer.sh direct_let --mutations
lake env bash audit/NativeProof/observer.sh mixed_compare --mutations --cases
lake env bash audit/NativeProof/observer.sh mixed_scalar_cases
lake env bash audit/NativeProof/observer.sh mixed_partial_cases
lake env bash audit/NativeProof/observer.sh mixed_visit_limits
lake env bash audit/NativeProof/observer.sh scoped_visits --mutations
lake env bash audit/NativeProof/observer.sh sparse_goal --mutations
lake env bash audit/NativeProof/observer.sh pruned_receipt
```

The full audit shares one build of this package. A standalone invocation
builds a temporary copy using `KAMOTSU` or the `kamotsu` on `PATH`. Set
`OBSERVER_AUDIT` to use a finished one.

The visitors are private functions of
[`np_lower.mkt`](../../../../../toolchain/nativeproof/np_lower.mkt). The
script appends the observers in [`production/lower`](../production/lower) to
copies of that file, one for the original and one for each edit in the JSON
files here, and links the copies as modules of one program with the
compiler in `MAKOTO_SEED` (`target/toolchain/makoto-seed` by default). Set
`LOWER_OBSERVER` to use a finished program for the unchanged lowerer. The
goal checks run the stored Core of the arithmetic checker, which the
observer refuses unless it has the audited digest. The scalar dispatch
check runs the operators over symbols and over numbers and compares both
with the reviewed forms in `scalar_forms.json`. The affine check compares
the constructor and the reduction loop with the digests that the runner
package pins. Generated proofs run through Lean and `leanchecker`. Executable
comparisons run with `lean --run`.

The input tables contain no observed graphs or verdict matrices. Each
comparison row holds two integer vectors for all six relations. Each scalar
row has its expected result sort (`none` for refusal) and the Lean
expression. The observer reads the same expression and builds the
production term from it, so both sides have one input. The ten compound
premise runs use the same input list on both sides. The Makoto driver binds
every observation to its position and checks counts before the host invokes
Lean. The visit counter, the operand visits and the methods behind the
integer model are compared with their reviewed text in `src/main.mkt` and
`integer_forms.json`. A change of that text needs a review of the model.

The integer corpus has 24 typed Lean terms.
The original and seven changed visitors run over exactly the same inputs.
The original must agree with Lean at every position and each change must
disagree somewhere. The Boolean and scoped-let checks instead generate
equalities for the original and inequalities for the chosen controls.
For scoped lets, each scenario starts with six declared inputs and one
local. Each step checks the ordered cache, locals, roots, graph and return
status. The sibling comparison also evaluates the emitted rows for equal
integers and for both unequal orders.

The comparison dispatch is separately extracted by `lowering.sh`. Run
`observer.sh mixed_compare` to check the dispatch alone or
`observer.sh mixed_compare_cases` to check the 72 compiled comparisons alone.
The comparison dispatch, pruned receipt, scalar dispatch and prefix checks
support `--write`. The checked-in Lean files retain their historical labels.

The prefix check reviews the source of the signed rows and the original
normalized traversal and reducer hashes before compiling the event probes.
The direct receipt controls compare the same compiled projection with a
wrong sentinel sign and reversed columns, then check changed weights in Lean.
The goal checks add the omitted premises, the signed roots, the columns and
the visits of a goal to the term arena at the places in `goal_hooks.json`
and `visit_hook.json`. No term is read from there.
The scalar check separates symbolic execution on hidden coefficients from
the concrete observer. It requires four distinct slope combinations for
every ordered pair of input sorts and each of 15 operators.

The mutation modes require all four changed dispatches to fail in
`MixedCompare`, each of six scoped changes to alter an actual trace, and
all nine sparse changes to compile and fail for the stated reason.
