# Ground evaluator source audit

Run these checks from the repository root with the bootstrapped toolchain
and the [Lean prerequisites](../../../../../docs/native-proof-tasks.md) available.

```sh
audit=formal/lean/audit/NativeProof
bash "$audit/ground_source.sh" --mutations --big-proofs
bash "$audit/raw_ground.sh" --cases
```

Both drivers build temporary copies of this package and of the
[runner](../runner/README.md). Set `KAMOTSU` to choose the compiler, or
`GROUND_EVAL` and `NATIVE_PROOF_AUDIT` to select matching prebuilt
executables. `GROUND_OBSERVER` and `MAKOTOC` select prebuilt programs of the
evaluator observer and the front end, otherwise
[tools.sh](../production/tools.sh) builds them with `MAKOTO_SEED`.
Use `--write` for a deliberate regeneration of the Lean source. The raw
driver rewrites the case file only when `--cases` is also present.

[The reader](../runner/src/ground.mkt) takes every operator, zero case,
cast limit and relation of the arithmetic out of
[ob_ground.mkt](../../../../../toolchain/obligations/ob_ground.mkt) and
[ob_big.mkt](../../../../../toolchain/obligations/ob_big.mkt). A choice must be
one of the [known forms](forms.tsv), which also gives its Lean text. The rest
of the evaluator, of the integer arithmetic below it and of the fold of big
integer examples is compared with reviewed digests, as are the
[functions](../runner/reviewed.tsv) that select a value in the context, a
codec or a closed goal. The raw model takes the operators from
[ob_term.mkt](../../../../../toolchain/obligations/ob_term.mkt) and the operands
that end an evaluation early from the same text of the evaluator.

The [observer](../production/ground.mkt) executes the production evaluator
in `toolchain/obligations`. `cases` prints closed expressions with their
results and compares long edited vectors and 9,360 word cases inside. `raw`
prints the tree and the tagged result of the evaluator itself. Every
[changed evaluator](../production/ground/changes.tsv) is built separately
from a copy with one edit, which must match exactly once. For bounded
evaluation a changed result, a failed check or a refusal by the observer
detects the change. A failed launch or a signal fails the audit. Raw
evaluation requires a changed result and a successful exit for every edit.
Rows of the kind `selection` change the text around the fold of examples,
which the reader must refuse. Rows of the kind `proofs` change one operator to
another known form. Their proof controls first compile an unmodified Lean
baseline and require a located error in `GroundValues` for each.

The results below belong to the evaluator of revision 48cecfbf, which this
audit read before.

The migration compared all four generated Lean files, five exact-operator
proof cases, four staged Rust files and 19 Rust mutation outcomes with the
previous tools. Source comparisons agreed on 59 accepted and 46 rejected
changes. The bounded check covered 97 original expressions, 9,360 word cases,
both contextual selectors, eight refusals, twelve compiled mutations and
four failed Lean proofs. Raw evaluation covered 109 tagged cases, twelve
original expressions and seven compiled mutations.

The release verifier replayed all 3,161 goals. The locked build reproduced
the executable and Ofuda byte for byte. All 705 interpreter examples agreed
with their native results.
