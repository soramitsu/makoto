# Package identity for saved Learn functions

After the [bootstrap](../../README.md#start-without-rust), run this
from the repository root.

```sh
sh toolchain/learn/general/learn.sh examples/learn-general --evaluate \
    --item calibration::corrected --input 100 --message-format json --package-review
```

The output is 209. In the `makoto-evaluate/1` report, `original` identifies
the library that supplied the function. When comparing two functions,
`learned` identifies the second library. Both records have the same
package digests when the functions share a checked snapshot.

| Field | What it identifies |
| --- | --- |
| `source_lock_digest` | The seed resolver's source log. The evaluator reports this even without `--package-review`. |
| `sources` | The ordered inventory of paths, roles and file digests, including package policies and proof scripts. |
| `review_digest` | The candidate specification review subject, or `null` when there is no public executable or a public executable lacks a sealed declaration. |

The [sensor comparison](../evaluate/README.md) changes the learned body
and keeps its sealed declaration. Its two source inventories differ and
the review digests match. Editing a specification, even a comment,
changes the review digest. Adding a proof script changes only the
inventory. Editing a policy changes the inventory and can also change
the review digest, even when the seed lock stays the same.

These are measurements of candidate packages. Only the supplied calls
run. A matching digest supplies no signature, approval, proof replay
or release authorization. The [review and release checks](../../../docs/specification-review.md)
remain separate.

## Review a fit

For a numeric model or a [sorted lookup](../../../examples/learn/README.md),
pass `--package-review` to `general/learn.sh`. This requires a complete
review subject. Use `--expect-review DIGEST` to additionally pin the subject
to a known `sha256:` value. The command accepts 64 lowercase hexadecimal
digits after the prefix.

The learner compares the input inventory to a private copy, including
proof scripts. It excludes the previous proof lock. For a new function
it checks the intended declaration before trying any fitted bodies.
The candidate must keep that declaration's review digest. A user-supplied
pin applies to the input and all later snapshots. Before publication
the learner recomputes both the candidate inventory and the review.
The report includes `input_sources` for existing packages, `output_sources`
and `review_digest`. The digest identifies the interface even when
source proofs have yet to run.

Run `sh toolchain/learn/general/package-check.sh target/toolchain` to
exercise the two-step fit, refusal of an edited companion and the rules
for inferred names. The reference check below constructs both bodies
separately and checks all four combinations of source inventories.

## How it works

The [evaluator](../evaluate/evaluate.sh) checks the locked library before
adding measurement code. The [identity reader](main.mkt) reconstructs
the resolver log and checks it against that same lock. It reads a local
[dependency graph](graph.mkt) and checks [regular source files](inventory.mkt)
against the log. A linked module keeps its ordinary source and script
paths. Only the dependency manifest and policy receive a
`dependencies/NAME/` prefix. The synthetic library entry is excluded.
[Proof script names](scripts.mkt) must belong to their own module,
including one-based example numbers.

The [declaration reader](declarations.mkt) checks for a separate contract
for each public executable. [Interface hashing](interfaces.mkt) visits
specification dependencies before their callers and reuses each shared
digest. The [review subject](subject.mkt) orders the interfaces and
transitive dependencies by name. It includes capability grants and the
[effective policy](policy.mkt) of each package. An explicit empty
`Kotowari.toml` uses the strict package defaults. An absent file adds
no capability ceiling or rebuild request.

The reader supports local, trait-free libraries in the seed manifest
subset. It refuses source graphs selected by `Kamotsu.sources.lock`,
carried standard library inputs, generic or trait declarations, proof
imports, ambiguous references and unsupported policy syntax. Such
failures stop evaluation before publishing a report. The reader relies
on the checked linked stream and does not perform Kamotsu's full
per-dependency qualification. Use the ordinary evaluator without
`--package-review` when only the measured rows and seed locks are needed.

## Reproduce the checks

```sh
work=$(mktemp -d)
export LEARN_REVIEW_TOOL="$work/review" EVALUATE_PARTS="$work/parts"
sh toolchain/learn/review/build.sh target/toolchain/makoto-seed "$LEARN_REVIEW_TOOL"
sh toolchain/learn/evaluate/build.sh target/toolchain/makoto-seed "$EVALUATE_PARTS"
sh toolchain/learn/review/policy-check.sh target/toolchain
sh toolchain/learn/review/declarations-check.sh target/toolchain
sh toolchain/learn/review/scripts-check.sh target/toolchain
sh toolchain/learn/review/reference-check.sh "$LEARN_REVIEW_TOOL" target/toolchain
sh toolchain/learn/review/check.sh target/toolchain
unset LEARN_REVIEW_TOOL EVALUATE_PARTS
```

The [reference check](reference-check.sh) uses explicit interface edges,
a second canonical JSON writer and a system SHA-256 implementation.
It compares the entire inventory, interface list, subject and digests,
then evaluates a package whose two dependencies share a leaf. The
[command check](check.sh) exercises identity changes and clean refusals.
Use `SANITIZE=1` in the environment before building to repeat with
address and undefined behavior checks.
