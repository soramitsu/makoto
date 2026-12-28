# Recognizing counters from Core bytes

[The byte reader](LoanRecognizeBytes.lean) takes one argument, a list
of octets. It parses one JSON tree with depth budget 256, checks the
canonical encoding against the full length and little-endian value,
decodes the schema and runs the [recognizer](LoanRecognize.lean).
Equal packed bytes imply equal octet lists, including any trailing zeros.

For any successful `readBytes raw = some a`, the theorem `bytes` gives
a unique projected program and proves `Verified` for every projection
of those octets. The result includes the inferred fragment, checked
signatures and layout, borrower interface, grouped code, declared
procedure promises and the [frame and schedule conclusion](LOAN-CANONICAL.md).
There are no external fragment, syntax fuel, temporary count, interface
or scalar rule premises.

## What the recognizer checks

* The [graph comparison](LoanRecognizeInterface.lean) reads the actual
  program's borrowed graph and compares both structure definitions,
  procedure entries, blocks, sites, plans and entry index against
  `Sequence.Demo.series 1`. The services reader checks the helper's
  instructions and resolves all three plans. Together these checks
  are equivalent to `Interface p`.
* The [candidate generator](LoanRecognizeShape.lean) examines the
  outer loop after the four update statements. It recovers dispatches,
  continues, nested loops and conditional subtrees. Empty sequences
  disappear and the result uses explicit empty tails. It ignores
  some operands and treats unrecognized statements as contributing
  nothing to the candidate. This step alone never grants acceptance.
* The layout reader gives the number of slots beyond the seven required
  locals. The recognizer checks parameter positions and modes, immutable
  and mutable slots, helper layout, and that both procedures are private,
  are not tests and have no contract cases. It runs the separate
  [scalar and control test](LOAN-RULES.md) with the inferred fragment,
  that slot count and syntax fuel `depth fragment + 8`. The entire
  grouped code must equal the emitted counter, including the update,
  operands, nested loops and jumps. The syntax fuel bounds the reader.
  The execution proof covers every legal schedule.
* The [family theorem](LoanRecognizeWitness.lean) proves successful
  recognition for every synthetic fragment, including arbitrary finite
  compositions. Reassociation preserves the grouped code, width and
  depth. The conclusion holds even for left-associated sequences
  and empty fragments. The theorem is about synthetic decoded programs.
  The file reader additionally requires the canonical JSON input and
  its depth budget.

For every input byte and four arbitrary rows of seven bytes each,
the private counter returns that input as a 16-bit value and leaves
the specified array writeback in slot 1. Slots 0, 2, 3 and 4 hold the
original input, zero remaining count, final total and false guard.
The declared scalar postcondition holds. The proof gives the frame
bounds and destination property for ordinary and traced paths, with
uniform traced results across legal writeback orders.

## Scope

The only premise of `bytes` is successful recognition. Its execution
conclusion quantifies over the typed input family and legal orders.
The model fixes twelve function slots with entry 11, counter 9,
helper 10, the specified borrowed graph and an empty projected main.
The conclusion concerns the private counter in the Lean model.
It does not prove invocation from main, validate arbitrary program
shapes, or prove equivalence to every Rust interpreter step. It infers
its loop assertions for the recognized code. It does not establish
arbitrary source annotations, source lowering, original goal identities,
or acceptance of serialized Ukehi receipts. Existing receipt and release
checks remain separate. General S1 remains open.

## Evidence and controls

[The captured cases](LoanRecognizeCases.lean) reduce both recognition
results in the kernel. A finite unfolding of the recursive candidate
reader is proved equal to that reader for every list. At zero unfolding
depth it uses the full reader. The theorem `two_releases` combines these
results with the original kernel-checked encoding and schema projections.
The raw parser ran in the VM on the two actual files. No VM result is
an input to the kernel proofs.

| Captured Core | Bytes | Syntax fuel | Boolean temporaries |
| --- | ---: | ---: | ---: |
| Earlier nested counter | 19,581 | 13 | 2 |
| Grouped counter with choice | 20,200 | 16 | 3 |

[Two kernel controls](LoanRecognizeRefuse.lean) isolate the importance
of the graph and services tests. Deleting the helper's initial dispatch
preserves the scalar check, signatures and borrowed graph. Moving a
borrower call site preserves the scalar check, signatures and service
plans, and the graph reader still succeeds. The full recognizer refuses
both edits. It also refuses a wrong entry and any alteration that fails
the required helper specification or counter promises.

[The VM controls](LoanRecognizeVM.lean) repeated both isolated edits
on both releases. Each file yielded four rejected byte edits, 22
rejected declaration or graph edits and five rejected edits whose
inferred candidate stayed identical, including the two isolated
examples. All 62 refusals passed. Ten synthetic programs also passed,
including 64 dispatches and 18 nested choices.

The measured incremental replay trusted 579 earlier objects after
matching all regenerated parent sources. Lean and `leanchecker` 4.30.0
checked seven new proof modules. The dependency audit checked 340
theorem declarations. A separate walk verified 19 required declarations
and 20 exclusions for the general byte theorem and 25 required declarations
and 11 exclusions for the joint release theorem. Both proofs exclude
the prior manual service and body proofs for these two counters.
The general theorem also excludes the two concrete recognition proofs.

## Reproduction

Run `sh formal/lean/audit/S1/loan_cases/check.sh` from the repository
root to check the three assumption audits and the dependency walks against
their original digests. This fixture uses simulated reports for the
archive and refusal checks. It requires `jq`, `shasum` and Kamotsu built
from this checkout.

Use Python 3.12 from the repository root, with `prior` set to the
extracted Sail qualification, `s` to the dispatch qualification's
`s1` directory and `work` to an existing scratch directory. First compare
the archived report, regenerated proof inputs and both actual Core files.
This command runs without Lean.

```sh
x=formal/lean/audit/S1
run_recognition() {
  python3.12 -OBS "$x/loan_recognize.py" --bundle "$prior/s1" --dispatch "$s" "$@"
}
run_recognition --archive "$s/recognize"
```

To replay all sources with Lean and `leanchecker` on `PATH`, use a
fresh output directory. On macOS the measured run raised the shell
stack limit to 65,520 KiB.

```sh
run_recognition --work "$work/recognize" --jobs 2
cmp "$work/recognize/report.json" "$s/recognize/report.json"
```

For incremental replay after [the preceding proof](LOAN-RULES.md),
add `--checked "$work/rules"` to the first command in the last block.
This mode trusts those earlier object files and recompiles every new
module.
