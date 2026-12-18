# Checking a Windows translation

For each console package, the [release generator](core_link.py) emits a
`*_certified` theorem that combines two results for **the same Core bytes**.
`*_contract_checked` proves the public functions satisfy their contracts in
the decoded fragment. `*_validated` proves that the linked Windows entry
implements the Core entry under the modeled I/O conditions. The drivers
check both conclusions, their conjunction and the original `*_release`
entry correspondence in Lean and `leanchecker`. The
[archive check](compare_targets.py) reconstructs these declarations and
compares Core bytes between targets.

[CoreBytes](CoreBytes.lean) proves that two successful serializations to
the same packed bytes recover the same JSON tree, even at different depth
bounds. The proof reads each encoded subtree with its remaining suffix.
It covers all fields, including spans and erased specifications. The
recovery function is only a proof device. Acceptance always requires
exact reserialization, including the length, followed by successful
projection into the selected Core fragment.

## Public function correctness

[Receipt binding](receipt.py) recomputes the source and interface digests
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
`refine.py` output, run the following at the repository root with the
[pinned Lean tools](../../lean/lean-toolchain) on PATH.

```sh
python3 -B formal/native/windows/contract_check.py x86_64 --unsigned --mutations \
  --inputs target/windows-inputs/x86_64 --proofs target/windows-proofs/x86_64
```

For [hosted inputs](README.md#authenticate-a-hosted-run), replace
`--unsigned` with `--run-id "$run" --attempt "$attempt" --commit "$revision"`.
The replay reads only Core data from the proof archive and regenerates
the Lean sources in a fresh directory. Both schedule jobs also require
the mutation checks. They change the octet specification text and typed
result independently, remove pair preconditions, change the mask model
operator and delete a transfer postcondition. The writer proofs include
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

```sh
python3 -B -m unittest core_link_tests compare_tests refine_tests
```

The validators assume the admitted Core, fragment semantics and Windows
machine model described in the [entry audit](README.md). A successful
validation covers the particular translation. Completeness for arbitrary
compiler output, other Core constructs, and physical CPU and OS behavior
remain open.
