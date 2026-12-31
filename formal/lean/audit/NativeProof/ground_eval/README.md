# Ground evaluator source audit

Run these checks from the repository root with the bootstrapped toolchain
and the [Lean prerequisites](../../../../../docs/native-proof-tasks.md) available.

```sh
audit=formal/lean/audit/NativeProof
bash "$audit/ground_source.sh" --mutations --big-proofs
bash "$audit/raw_ground.sh" --cases
```

Both drivers build temporary copies of this package. Set `KAMOTSU` to choose
the compiler, or `GROUND_EVAL` to select a matching prebuilt executable.
`GROUND_OBSERVER` and `MAKOTOC` select prebuilt programs of the evaluator
observer and the front end, otherwise [tools.sh](../production/tools.sh)
builds them with `MAKOTO_SEED`.
Use `--write` for a deliberate regeneration of the Lean source. The raw
driver rewrites the case file only when `--cases` is also present.

[The guards](guards.rs.in) check the evaluator, selectors, codec and
quantifier paths against reviewed Rust fragments. [The arithmetic reader](src/arithmetic.mkt)
extracts the checked operators, casts, limits and zero cases. Each choice must
have a known Lean interpretation and reproduce the selected Rust token stream
when inserted into the independent [word](word.rs.in), [binary](binary.rs.in),
[truncation](trunc.rs.in) and [exact-integer](big.rs.in) templates. The
exact-integer check covers that complete module outside its tests.
The raw reader separately derives the infix enumeration and short-circuit
patterns from the checked source.

The [observer](../production/ground.mkt) executes the production evaluator
in `toolchain/obligations`. `cases` prints closed expressions with their
results and compares long edited vectors and 9,360 word cases inside. `raw`
prints the tree and the tagged result of the evaluator itself. Every
[changed evaluator](../production/ground/changes.tsv) is built separately
from a copy with one edit, which must match exactly once. For bounded
evaluation a changed result, a failed check or a refusal by the observer
detects the change. A failed launch or a signal fails the audit. Raw
evaluation requires a changed result and a successful exit for every edit.
The proof controls first compile an unmodified Lean baseline and require a
located error in `GroundValues` for each altered operator. They and the
source reader still inspect the legacy Rust evaluator, and
[changes.json](changes.json) holds their edits.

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
