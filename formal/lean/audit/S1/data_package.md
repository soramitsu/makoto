# S1 package replay on Windows sources

[DataPackage](DataPackage.lean) checks a finite table of certificates against
a canonical Core file. It decodes the program, checks the calls with
`handed`, computes the levels of the call graph, generates the obligations of
every function with a body and consumes exactly one proof per obligation in
order. A function without a body has an empty row. A function that fails
generation rejects the package even if its body has no obligations in Ukehi.

`Package.correct` proves that a successful result uniquely identifies the
program represented by the input bytes. For each body and every admissible
input meeting its preconditions, a run on the Lean call machine either
returns with the postconditions and the machine guarantees or exhausts a
resource budget. If the function must terminate, there exist sufficient
depth and step budgets for all runs with enough evaluation fuel. The result
quantifies over the interpretation of specification functions. For
console reads the theorem quantifies over every stream of completed
responses, including end of file. Each read consumes one response.
Hardware faults and blocking are outside that model. See
[the model](data_goal.md) for the supported constructs and assumptions.

The `Replay` structure requires a proof of validity for each accepted
obligation. [Mixed replay](DataPackageBounds.lean) supports direct and
selected interval certificates. [Raw file replay](DataPackageFiles.lean)
chooses the ordered interval checker for `bounds` and the arithmetic checker
for `direct`. Direct replay uses a stop hint based on candidate weights.
The hint only chooses a prefix.
The ordinary checker must accept the weights of every resulting matrix.
`filesEq` proves the interpreter's iterative byte packing gives the same
decision. The identity comparison with a release is separate.

## Using lemma calls

The [generator](DataGoalGen.lean) checks actuals in the caller, builds
the lemma's parameter environment and emits the preconditions. A call
also generates one `lemmaLaw` obligation per conclusion. Each uses the
facts from **before** the call. No conclusion can establish itself or
another conclusion from the same call. A missing body, bad parameter
index, repeated parameter or wrong argument count stops generation.
[Snapshots](DataGhostSound.lean) bind an immutable logical copy of a
slice. The runtime slot stays unavailable to moves and copies.

[Defined.verifyAt](DataPackageLaws.lean) checks the production receipt
row in order and checks every additional law through a separate proved
derivation. Its conclusion includes existence of a meaning satisfying
the checked specification definitions and correctness for every such
meaning. The [derivations](DataLawRoutes.lean) include the mask involution,
the byte round trip, the [ledger sum](data_lemma_sum.md) and three
[Norito writer laws](data_lemma_digits.md). The interpretation check
supports acyclic definitions in the given order, the singleton
recursive ledger sum and the [workspace model](DataWorkspaceModel.lean).
The latter takes `total(-1) = 0` to extend the recurrence outside its
declared domain. Its proof covers every argument list and makes no
uniqueness claim. The local writer model does not establish a
meaning for all 86 Norito definitions. A successful comparison of
writer laws alone cannot admit that package.

## Results

| Check | What the result establishes |
| --- | --- |
| [Steps](DataPackageCases.lean) | The released ten certificates for `twice` suffice for the two-body package under the existing `Released` premise. Missing or extra rows, missing or spurious evidence and invalid Core are refused. |
| [Octet](OctetComplete.lean) | The kernel proves package acceptance and correctness from the canonical x86-64 Windows Core. The public boundary function maps 255 to 0 and 256 to 77. The reader is checked for every modeled stream. |
| [Escape](EscapeComplete.lean) | The kernel decodes the 6,890 Windows Core bytes and proves the single function postcondition directly from the exact XOR assignment equation. The entry has an empty row and still passes every function check. |
| [Transfer](DataPackageFilesVM.lean) | The evaluator returned success for the x86-64 Windows Core, five bodies and all 20 function certificates. The kernel proves the general implication from success. The concrete success is a measured observation. |

The octet proof decodes 8,198 bytes of [Core](OctetData.lean), regenerates
[both questions](OctetAsked.lean) including all hypotheses, checks the
[two original files](OctetEvidence.lean) and verifies all six
[matrices](OctetMatrices.lean). The second question uses two split stops
and a row test to reproduce the producer's prefixes. The theorem needs no
assumption about the files or the producer. [OctetReader](OctetReader.lean)
regenerates three additional function obligations. Two call preconditions
follow by reflexivity in a disjunction. The checked addition uses the
byte's range and the failed equality test against 255. These are direct
[Lean proofs](DataGuarded.lean), independent of the reader's receipt
files. Each row specifies its proof route. A rejected receipt cannot
fall back to one of these rules. The six example questions remain separate.

The transfer observer checks the Core digest, certificate digests, base,
goal identities and proof status against the supplied Ofuda. It sends one
row per function to Lean, including the five empty builtin rows. Four
controls remove, duplicate or damage a certificate or append a byte to
Core. The eight example claims are identified separately. This observation
uses the Windows rules v1 archive. It supplies no general rules v2 proof.

## Reproduce

Use Python 3.12, Lean 4.30.0 and `leanchecker` on Linux or WSL. Start in
the repository root. Allow up to 7 GB of memory per parallel Lean process.

```sh
audit=formal/lean/audit/S1
python3 -B "$audit/data_package_tests.py"
python3 -B "$audit/data_package.py" --work /tmp/s1-package --jobs 2
```

For a comparison to the original octet bundle and a fresh transfer replay
supply the two Windows qualification zips and the canonical Core emitted
for transfer. The Core file contains no trailing newline. Each work
directory must be new.

```sh
python3 -B "$audit/data_package.py" --work /tmp/s1-windows --jobs 2 \
  --octet "$REVIEWED/octet.zip" --transfer "$REVIEWED/transfer.zip" \
  --core "$CORES/transfer.json" --escape /tmp/s1-windows-comparison/inputs/escape.json
```

For `--escape`, use the canonical Core from the
[Windows reader comparison](real_goals.md), here shown with its work
directory set to `/tmp/s1-windows-comparison`. The octet comparison
expects the exact archived compiler base and files.
A different build can give a different base even for identical source.
The general theorem and the embedded octet proof can be checked without
an archive. These comparisons do not authenticate reviews, inspect a PE,
prove the behavior of console writes, or change any Ofuda stage.
[The real program comparison](real_goals.md) measures agreement with
Ukehi independently of certificate replay.
