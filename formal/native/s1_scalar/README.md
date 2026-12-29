# Scalar receipt replay

Build Kamotsu from the same checkout as the audit. Set `KAMOTSU` to that
executable or put it on the tool path. Run the portable checks from the
repository root with `sh formal/native/s1_scalar/test.sh`.

## Live proof generation

Use the [direct driver](../../lean/audit/S1/corevc_native.sh) with a frozen
compiler and its matching test harness. The [reproduction commands](../../lean/audit/S1/CORE-VC-NATIVE.md#reproduction)
cover a four-goal minimum program and the longer call, loop and recursion
proofs. Both the ordinary and locked releases must verify independently
and match before proof generation. The [direct proof generator](direct.sh)
compares each actual kernel call with the independently read matrix and
weights. It also checks the embedded kernel against the production pin.

The [replay planner](src/direct_replay.mkt) orders the selected modules
using [s1_package](../s1_package/README.md), checks each requested cache
pair and prepares a fresh inventory from the source hashes and proof logs.
Only use `--reuse-imports` and `--checked` with a trusted proof tree.
Source equality alone cannot establish the provenance of a Lean object.

The [mixed and structured programs](templates/Joined.json) share the
[direct receipt generator](direct.sh). For each counterexample the
[packet generator](packet.sh) checks the goal ID, the number of binders
and any required ordinal before inserting the witness. The archive
driver then [checks the entire import graph](../s1_archive/README.md#mixed-and-structured-callers).

## Archived releases

The [scalar driver](../../lean/audit/S1/corevc_scalar.sh) accepts one of
four stages. Each stage includes its predecessors.

| Stage | Additional evidence |
| --- | --- |
| `verified` | Core, ordered statements, direct weights and independent kernel calls |
| `automatic` | Inferred call mode, ranks, binder renaming and reduction budgets |
| `published` | Manifest rows in declaration order and named evidence in lexical order |
| `identity` | Domain-separated byte and statement identities |

Use the matching direct archive, including its `cold/direct.json`, and
the source revision that produced the selected report. For example, with
`bundle` set to the extracted archive, run

```sh
audit=formal/lean/audit/S1
work=$(mktemp -d)
sh "$audit/corevc_scalar.sh" identity --bundle "$bundle" --jobs 2 \
    --report "$work/identity.json" --tree "$work/objects"
sh "$audit/corevc_scalar.sh" identity --bundle "$bundle" \
    --check-report "$work/identity.json"
sh "$audit/corevc_entry.sh" --bundle "$bundle" --report "$work/entry.json"
```

Fresh replay runs Lean 4.30.0 and `leanchecker` for each module. It checks
the transitive theorem dependencies before running the separate interpreter
exercise. The offline path regenerates the same proof text and validates
every nested report and source identity against the published pins. It
does not run Lean. A different release, changed dependency or different
report encoding requires separate qualification. The drivers have no
option to override a published digest.

The [entry check](../../lean/audit/S1/corevc_entry.sh) applies exactly the
three reviewed changes to the loop release. An optional `--kamotsu FILE`
selects the separately pinned verifier to build, verify and compare both
ordinary and locked releases with an empty tool path. This is distinct
from `KAMOTSU`, which builds the audit tools. With `--report`, passing
both `--trusted-objects "$work/objects"` and
`--identity-report "$work/identity.json"` explicitly trusts the 212
source-matched parent objects. Omit both options to check them from source.

The shell scripts handle temporary directories and process execution.
Makoto validates the packet, renders the proofs and assembles the reports.
The original scalar reader, receipt identity checker and matrix model
remain separate executables. The generator compares the reconstructed
calls with the trace before using their terms. A matching input or
report alone does not establish any claim about the machine code.
