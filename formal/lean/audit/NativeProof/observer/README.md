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

The full audit shares one build of this package. The affine check uses
the runner package's Rust tokenizer and verifies the historical SHA-256
of the entire constructor and reduction loop. A standalone invocation
builds a temporary copy using `KAMOTSU` or the `kamotsu` on `PATH`. The host
driver uses Cargo’s locked offline graph, `jq` to locate its libraries, and
`rustc` to compile the observers against the checked-out production source.
Generated proofs run through Lean and `leanchecker`. Executable comparisons
run with `lean --run`.

The input tables contain no observed graphs or verdict matrices. Each
comparison row holds two integer vectors for all six relations. Each scalar
row pairs a Rust input with its expected result sort (`none` for refusal)
and the corresponding Lean expression. The ten compound premise runs use
the same input list on both sides. The Makoto driver binds every observation
to its position and checks counts before the host invokes Lean. Changing a
fixture requires reviewing both input representations.

The integer corpus pairs 24 Ukehi expressions with typed Lean terms.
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
The scalar check separates symbolic execution on hidden coefficients from
the concrete observer. It requires four distinct slope combinations for
every ordered pair of input sorts and each of 15 operators.

The mutation modes require all four changed dispatches to fail in
`MixedCompare`, each of six scoped changes to alter an actual trace, and
all nine sparse changes to compile and fail for the stated reason.
