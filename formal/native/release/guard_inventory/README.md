# Release guard inventory

Run `sh formal/native/release/guard_inventory/test.sh` with a matching
Kamotsu, jq, xxd and shasum. The fixture checks the exact Lean source
against hashes produced by the previous generators. It exercises a linked
routine, all eight body families, and four kinds of saved-register loan.
Changed function bounds, a missing failure site, incorrect stack offsets,
incomplete or repeated claims and a missing compressor call must fail.

## Regenerate call-site proofs

Use a matching verifier, compiler and source package. `$library` must
contain the accepted `source/` and `build/` directories.

```sh
bash formal/native/release/composition.sh --library "$library" --package "$package" \
    --compiler "$compiler" --kamotsu "$verifier" --out "$work"
```

The [driver](../composition.sh) checks the rebuilt library against its
candidate and invokes the source verifier. It collects the sixteen
[domain reports](../composition_controls/sources.json) and derives the
actual internal calls, Darwin imports and stack probes. The archive
reader checks both site inventory digests and the image digest before
publishing `composition.json`. Use `--replay PROOFS` to supply prior
domain proofs and `--policy FILE --reviews DIR` to select the review
inputs for fresh verification.

## Composition index

Run `bash formal/native/release/composition_index.sh IMAGE CORE MANIFEST OUT`
to index completed proofs. [The archive reader](src/archive.mkt) requires
all 16 checker roles. Each has a relative or absolute `file` and its
`sha256`. The `source` object uses the same fields for `core`, `ofuda` and
`replay`, plus an optional [revision receipt](../revision/README.md)
under `revision_receipt` with its `repositories` mapping. Relative paths
start at the manifest directory. The optional `protected_guards` object
names the body, reload, normal, flow, linked and typed reports. These
require the existing Lean modules. The [admission reader](src/admission.mkt)
binds each source file to its module and object, resolves the call PCs
in the linked function ranges and re-reads each failure instruction. The
[replay driver](replay.sh) compiles the resulting theorem and checks
that the source inputs still match before publishing.

The source reader checks the raw signed bytes and verifier transcript.
The independent image reader resolves both Core entry tables against the
same library. Only then are the checked domain reports joined. The index
checks the identities of previous proofs and preserves their hypotheses.
It does not rerun those proofs or establish package-wide refinement.

The [transfer reader](src/transfers.mkt) also scans every original Arm64
function in the composition check. It resolves each immediate call and
each branch leaving a function to a linked entry or a Darwin import.
The [evidence checks](src/claims.mkt) match each caller, callee, target and
reachability verdict with the observed instructions. They also bind the
two kinds of stack checks to their original symbols and addresses.
The [summary](src/summary.mkt) checks image and Core identities, retains
the stated domain of each proof, and hashes the published JSON bytes.
The fixture exercises backwards tail calls, overlapping evidence, edited
addresses, missing probes, mixed images and changed Core identities.

[The guard body checker](../guard_bodies/README.md) binds the image to its Core and
supplies the independent instruction decoder's observations. The Makoto
scanner partitions functions into blocks of up to 80 instructions and
checks each failure site against the complete code stream. The generated
package theorem combines the observed save and reload words with the
frame and write-window claims in entry order. The original hypotheses
remain part of every constituent statement.

[The saved return slot host](../link_slot_memory_package.sh) checks the
module and report hashes and extracts the footprint theorem signatures.
Makoto constructs the specializations and rejects duplicate theorem names.
Both hosts submit the generated modules to Lean and leanchecker before
writing reports. Use the root of the existing guard proof directory as
`guards` for these commands.

```sh
sh formal/native/release/failure_flow.sh --mode bodies "$image" "$core" "$work/bodies" "$guards"
sh formal/native/release/link_slot_memory_package.sh --loans-only "$image" "$guards" "$work/loans"
```

The loan command expects `bodies` inside the guard archive. The complete
`sh formal/native/release/guard_package.sh IMAGE CORE OUT` run produces that layout automatically.

## Failure exclusion

The [guard observer](../guard_observer/README.md) supplies the `flow`
mode with the complete text section, the decoded entries,
imports and stack probes, and the independent guard observations. It
matches each gate to a normal-return proof and checks each failure call's
actual instruction and target. The gate model excludes transfers into
the middle of a comparison or directly into a fatal call. The generated
Lean modules check up to eight blocks of 64 instructions each and join
their proofs in a balanced tree.

With the control bounds in `control` and all eight body groups, reload
proofs and normal-return proofs in `guards`, run these commands.

```sh
sh formal/native/release/failure_flow.sh --mode flow "$image" "$work/flow" "$control" "$guards"
sh formal/native/release/failure_flow.sh --mode linked "$work/flow" "$guards" "$control" "$work/linked"
sh formal/native/release/failure_flow.sh --mode typed "$work/flow" "$work/linked" "$guards" "$control" "$work/typed"
```

The `protected` mode joins the body, reload, normal, flow, linked and
typed reports in reload order. The host hashes the actual Lean modules,
checks the corresponding compiled files exist, and supplies the linked
failure words and image and Core identities. Makoto reconciles the reports,
including the signed spill displacements, branch sites and every typed
variant. Lean independently checks the emitted entry, gate and failure
tables against the imported whole-image theorem.

A composition manifest that includes `protected_guards` names each of
those six reports by file and SHA-256. Put the index output beside the
manifest for the mutation replay.

```sh
bash formal/native/release/composition.sh --index-replays "$index" --image "$image" --core "$core" --out "$(dirname "$index")"
sh formal/native/release/composition_mutations.sh --index-replays "$index" --image "$image" --core "$core"
```

On image `2b1150f4de4057b829f617219b8e24a08ff7dfcab16d70d21ad49e19c3a84e89`,
the flow proof covers 156 entries and 11,288 instructions. The six
reports agree on 33 guarded entries and 43 typed variants. The result
assumes normal execution, the specified ABI and memory observations,
and a valid saved guard at each comparison. The small fixture
[protected.json](protected.json) projects the observations to one routine
for the renderer tests. The full proof still requires all linked entries.
