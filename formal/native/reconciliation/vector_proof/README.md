# Grouped record_batch proof

The grouped batch has 422 linked words. This package proves words 0–421
in three parts and leaves the scalar tail at the `BL` to
[vector_scalar.sh](../scalar_suffix/README.md).

| Suite | Words | Claims |
| --- | --- | --- |
| [entry](src/entry.mkt) | 0–71, 412–421 | Eight shape decisions, the private frame, the handoffs to words 72 and 381, register restoration and publication of the 96-byte ledger |
| [step](src/step.mkt) | 72–279 | Eight rows per step, 32 steps per group, 14 loads, 11 accumulators, masks and both loop exits |
| [commit](src/commit.mkt) | 280–411 | Seven overflow guards with rollback, the two 64-bit counts and five 128-bit sums, and all eight suffix arguments |

`cuts` holds the shared layout of registers and stack slots at word 72.
`forms` decodes just the instruction forms that occur in this batch.
Any other word leaves the proof open.

## How a claim is settled

`questions` runs the symbolic execution and writes one SMT-LIB script.
[Z3](run.sh) answers it. `results` runs the same execution again and
reads the answers in order. A claim holds when Z3 simplifies it to
`true` or finds its negation unsatisfiable. The first other answer is
the reported reason. An answer that is missing, extra or malformed
stops the replay with a failure.

The package has no solver of its own. Z3 5.5.0, this translation of the
instructions and the contract of the scalar callee stay in the trusted
base. The entry proof assumes ordinary accessible memory without aliases
or interference, as listed in [entry.mkt](src/entry.mkt).

## Commands

```sh
d=formal/native/reconciliation
sh "$d/vector_proof/test.sh"
Z3=z3 VECTOR_PATHS=PATH sh "$d/vector_proof/test.sh"
sh "$d/vector_proof/run.sh" entry --controls
sh "$d/vector_proof/run.sh" step --controls
for suite in entry step commit; do
  sh "$d/vector_proof/run.sh" "$suite" --image "$image" --kind chain --mutations
done
```

`test.sh` replays recorded answers for the batch of both links and for 19
changed words of the commit part. With `Z3` it asks every question again.
With `VECTOR_PATHS`, a built [vector_paths](../vector_paths/README.md),
it also replays the entry and step controls. With `IMAGE_TOOL`, a built
[image reader](../../image), it checks a small Mach-O file that holds the
pinned batch. `PATH_CONTROLS`, a built [file reader](../path_controls), adds
the refusal of `grouped_observe.sh` for a link with a second symbol that
ends like the batch. The expected reports and reasons come from the three Python
checkers that this package replaces.

`run.sh` reads one regular file of at most 1 MiB and accepts just the two
pinned batches. `KAMOTSU` builds the readers. Set `VECTOR_PROOF`,
`VECTOR_PATHS`, `IMAGE_TOOL`, `TIMED_CLOSURE` and `IMAGE_FIELDS` to use
finished builds. The report has the members of the archived ones, apart
from the Capstone version.
