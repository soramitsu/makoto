# Checking a Windows translation

For each console package, the [release generator](core_sources/src/main.mkt)
and the [Core projection](projection/src/main.mkt) supply the terms of a
`*_certified` theorem that combines two results for **the same Core bytes**.
`*_contract_checked` proves the public functions satisfy their contracts in
the decoded fragment. `*_validated` proves that the linked Windows entry
implements the Core entry under the modeled I/O conditions. The drivers
check both conclusions, their conjunction and the original `*_release`
entry correspondence in Lean and `leanchecker`. The
[archive check](compare_targets.sh) reconstructs these declarations and
compares Core bytes between targets.

[CoreBytes](CoreBytes.lean) proves that two successful serializations to
the same packed bytes recover the same JSON tree, even at different depth
bounds. The proof reads each encoded subtree with its remaining suffix.
It covers all fields, including spans and erased specifications. The
recovery function is only a proof device. Acceptance always requires
exact reserialization, including the length, followed by successful
projection into the selected Core fragment.

## Public function correctness

[Receipt binding](receipt.sh) recomputes the source and interface digests
for 11 sealed specification files. [Sealed](Sealed.lean) reconstructs both
the declarations' spelling and their typed Core expressions from the
same [ten interface descriptions](Interfaces.lean). It checks public
names, argument modes and types, call targets, binders, preconditions,
postconditions, decreases clauses and 11 model definitions. Locations
are erased after checking their file of origin. The spelling comparison
normalizes indentation and line breaks and skips blank lines, whole-line
comments and standalone examples in a restricted alphabet. The theorem
retains every file byte and the release digests cover the complete files.

The interpretation of these specific declarations is written by hand in
[SourceCorrect](SourceCorrect.lean) and [WriterCorrect](WriterCorrect.lean).
The proofs run the decoded bodies symbolically on arbitrary arguments in
their domains. They require successful execution and use monotonicity of
execution in the depth bound to establish uniqueness. `Sealed.Checked`
requires a successful projection and covers every successful projection
from the same bytes. The contract proofs use no Ukehi obligations as
premises.

| Packages | Public functions | What the proofs cover |
| --- | ---: | --- |
| [octet, pair, workspace](SourceContracts.lean) | 4 | Wrapping byte arithmetic, two disjoint buffers, recursive prefix writes and preservation of the tail |
| [mask, codec, divrem](WriterContracts.lean) | 6 | XOR, little-endian encoding, decoding and round trips, signed division and remainder including undefined inputs |
| [transfer, ledger, fill, search](WriterContracts.lean) | 4 | Balance conservation and failed transfers, untouched elements, range updates and search on sorted input |

To replay just these proofs from a trusted local export and its
`refine.sh` output, run the following at the repository root with the
[pinned Lean tools](../../lean/lean-toolchain) on PATH.

```sh
sh toolchain/driver/build.sh target/toolchain/makoto-seed target/makoto
export KAMOTSU="$PWD/target/makoto/bin/kamotsu"
sh formal/native/windows/refine.sh contracts x86_64 --unsigned --mutations \
  --inputs target/windows-inputs/x86_64 --proofs target/windows-proofs/x86_64
```

For [hosted inputs](README.md#authenticate-a-hosted-run), replace
`--unsigned` with `--run-id "$run" --attempt "$attempt" --commit "$revision"`.
The replay reads only Core data from the proof archive and regenerates
the Lean sources in a fresh directory. Both schedule jobs also require
the [Makoto mutation checks](core_sources/src/controls.mkt). They change
the octet specification text and typed
result independently, remove pair preconditions, change the mask model
operator and delete a transfer postcondition. The host requires exactly
one kernel type mismatch for each intended equality. Missing paths, obsolete
operators and empty lists to remove invalidate the controls. The writer proofs include
two erroneous implementations, one of which preserves the entry output.

These are proofs for a closed set of declarations and two execution
models. The interpretation of the templates, the correspondence of those
models to full Makoto semantics and general frontend admission remain
trusted. The machine result concerns PE entry execution. It does not
cover arbitrary direct calls to the compiled public functions through a
foreign ABI. The [stage rules](../../../kotowari/00-charter.md) still
require a general proof for S1 and separate frontend and backend results
for S2 and S3.

## Translation validators

* [Source.checkTranslation](SourceRefinement.lean) checks every byte
  string up to the claimed read count. It compares the source status,
  heap and unread input with a completed machine execution. For a
  positive count it also requires a different observation after changing
  the last event to a read error. An execution on any shorter tape would
  extend unchanged to both observations. Exhaustion never proves that a
  tape blocks. The prefix theorem extends these finite checks to all
  finite input strings. The `workspace` release reduces the Boolean
  check directly. The `octet` and `pair` proofs use the same prefix theorem
  with symbolic coverage of the one- and two-read cases.
* [Reader.validate](Reader.lean) allows the number of reads to depend on
  the bytes. At a branch it checks EOF and requires a consecutive range of
  256 children. At a leaf it proves no EOF was used and extends the result
  to every unread suffix. A batch can share machine steps up to a blocked
  request only when each subsequent execution completes and agrees with
  Core. A missing child or exhausted bound cannot establish coverage.
  Two validated images for the same Core agree at every event prefix,
  even with different read bounds.
* [Writer.checkTranslation](WriterRefinement.lean) checks projected
  execution, a zero exit status and the concatenated output. It checks
  the initial machine frame and closure of the supplied graph under
  write replies. The seven writer releases share their checked range
  proofs with this validator. The soundness theorem applies to any
  accepted graph, regardless of its producer.

Two validations of the same Core in the same fragment give equal
observations on every normal input prefix with a common event encoding,
or on any two successful write schedules. Arbitrary failed schedules
require equal chunk lengths and a common schedule. The proof derives
the chunk bytes from the unique source output. The
[writer controls](CoreWriterTests.lean) show why moving one boundary
can change which bytes survive a failed write.

With the pinned Lean tools on the path, run these checks from this directory.
Use Kamotsu and makotoc built together from this checkout and export
`MAKOTO_DRIVER` as in the [portable controls](README.md#portable-self-hosted-controls).

```sh
export KAMOTSU="$PWD/../../../target/makoto/bin/kamotsu"
sh projection/test.sh
sh core_sources/test.sh
sh core_links/test.sh
sh reader_plans/test.sh
sh receipt_checks/test.sh
REFINEMENT_LEAN=required sh refinement/test.sh
PE_LEAN=required sh pe_reader/test.sh
sh comparison/test.sh
```

The [refinement checker](refinement/src/main.mkt) binds the selected
provenance mode, executable, model files and ordered theorem dependencies.
The portable controls cover all ten sample sets, the seven output chunk
layouts and the pair sweep's two fallback cases. Setting
`REFINEMENT_LEAN=required` also compiles and kernel-checks the runtime
modules in a fresh directory and checks the 25 declarations in
[CoreEffects](refinement/CoreEffects.lean.in).

The [projection controls](projection_cases/src/main.mkt) apply ordered
path edits to the [reader](projection_cases/reader-cases.json) and
[writer](projection_cases/writer-cases.json) programs. The expected Lean
terms come from the original independent projections. Replay checks 17
exact terms and 134 rejected programs or noncanonical byte streams. The
control generator has no dependency on the [projector](projection/src/main.mkt).

The [transcript checker](core_sources/src/main.mkt) requires each
declaration's exact name and ordered list of axioms. It checks all four
declarations for a release. A mutation counts as rejected only when Lean
reports a single kernel mismatch for the intended equality and no other
error output.

The validators assume the admitted Core, fragment semantics and Windows
machine model described in the [entry audit](README.md). A successful
validation covers the particular translation. Completeness for arbitrary
compiler output, other Core constructs, and physical CPU and OS behavior
remain open.

## Readers with a variable number of reads

Pass `--reader-inputs target/windows-reader` to the
[Windows release check](README.md#reproduce-locally) and copy that separate
directory to the Lean host. From the repository root use a fresh compiler
for the same source revision.

```sh
sh toolchain/driver/build.sh target/toolchain/makoto-seed target/makoto
export KAMOTSU="$PWD/target/makoto/bin/kamotsu"
sh formal/native/windows/refine.sh reader x86_64 --bound 2 --jobs 3 \
  --inputs target/windows-reader --makotoc target/makoto/bin/makotoc --unsigned \
  --output target/windows-proofs/x86_64/reader
```

The [Makoto planner](reader_plans/src/plan.mkt) checks proposed byte paths
for depth, duplicate nodes and missing prefixes. It emits leaf batches,
then joins their ranges and the singleton branches in byte order. Lean
checks EOF at each branch and the coverage of all 256 next bytes.
The [archive tests](reader_plans/test.sh) also check empty plans and reordered
paths. The [independent reader](core_links/src/batches.mkt) reconstructs
each singleton and batch in the generated Lean terms, including branches
at the first and last byte.
The [native archive checker](reader_plans/src/main.mkt) requires a complete
ordered batch transcript. It regenerates the 83 Lean sources and checks
them and the toolchain pin before publishing a fresh archive. Run
`sh formal/native/windows/reader_plans/test.sh` for portable controls
using a simulated transcript. The host runs the compiler, Lean and
leanchecker for the release check above.

The [escape fixture](fixtures/escape/src/main.mkt) reads a second byte
only after byte 125. The check binds fresh Core to the verified release,
replays 513 cases in two branches and extends them to all finite input
strings. The Windows run adds two longer inputs. Controls reject pruning
at EOF, a missing second read, insufficient bounds and an absent image.
This is an unreviewed regression outside the signed package set. For
hosted runs replace `--unsigned` with the expected run ID, attempt and
commit as in the [attestation check](README.md#authenticate-a-hosted-run).
The final comparison regenerates all 65 proof batches and the exact
conclusion, checks the per-target compiler identity and compares both
the raw Core and ordered goal IDs and digests across architectures.

For another admitted reader, supply `--image FILE --core FILE` instead
of `--inputs` and `--makotoc`. This checks agreement of those bytes under
the model. The caller must establish release provenance and source admission
separately. The bound counts read attempts, including EOF. The number of
checks can grow exponentially with the bound.
