# Checking nested updates across ranked calls

[LoanForwardProgram](LoanForwardProgram.lean) discharges the relational
[summary rule](LOAN-SUMMARIES.md) for an entire class of procedure
graphs. The test takes the projected Core program, a rank, a table of
native length receipts by procedure and site, and proposed write scripts.
It takes no invocation states. A script lists the record field indices,
element index and new octet for each store in execution order. The
rank and scripts are supplied as untrusted hints.

## Scope of the result

The checker visits every present header in the sequence graph. Local
segments consist of zero or more literal index tests paired with
constant byte stores using their actual index slots. They can traverse
nested record fields starting at slot zero. Calls transfer the whole
exclusive reference in slot zero to slot zero of a unit-returning child.
Child parameters, target and loan checks, available slots and decreasing
rank are checked. The graph can contain non-tail calls, repeated callees,
shared callees and local segments before, between and after calls.

* [LoanForwardEffect](LoanForwardEffect.lean) connects the real assignment
  through a view to a recursive list replacement on the root value.
  [LoanForwardSegment](LoanForwardSegment.lean) checks each pair of Core
  commands, the ticket for its bounds site, the nominal layout, write
  permission, index vacancy, literal range and destination type. The
  scope and occupied slots advance after each write.
* [LoanForwardCall](LoanForwardCall.lean) proves that every permitted
  child reply reinstalls its actual output, preserves occupancy and
  implements the proposed effect. The checker concatenates the script
  of the named callee at each occurrence and checks exact list equality.
  It validates all those scripts against their own procedures.
* `Forward.sound` proves the summary obligations for every legal entry.
  The outer summary rule uses an empty optional ticket table to request
  ordinary local semantics. The inner segment checker already requires
  every write ticket and proves those ordinary steps. The proof yields
  the S1 verification conditions, total correctness, safe runs and a
  unique final frame whose root is the result of applying the script.
  [LoanForwardTrace](LoanForwardTrace.lean) also checks a second Boolean,
  `Forward.audited`, for the origins of the length facts.
* [LoanForwardOrigins](LoanForwardOrigins.lean) permits an immediate
  length fact or a single selected alias through the preceding call.
  An alias must have the corresponding Ukehi call-site name and
  reference position. `Forward.account` traverses finite derivations
  including each child and continuation. It proves the required
  positive facts in the actual pre-state of the corresponding store.
  The alias is valued at the actual child output. `Forward.coverage`
  supplies that trace together with the total correctness result.

All these theorems are in `Makoto.S1.Loans.Nested.Borrow.Forward`.
They use the earlier typed S1 sequence semantics. Other local
instructions, branching, recursion, multiple simultaneous loans, slice
arguments and subfield arguments to calls lie outside this checker.
The proof establishes the facts used by the length selectors. It does
not interpret every unused clause in arbitrary Ukehi contexts.

## Released example

[LoanForward.mkt](LoanForward.mkt) uses two arrays of eleven bytes in
nested records. The checker covers the complete decoded graph including
the empty main. There are five borrowing procedures with seven static
calls. Two leaf stores use direct length selectors. Inside `swap`, a
store after returning from `left` uses a congruence selector with alias
`cw0_0` and root `x1_d`.

The generated module `LoanForwardEvidence` receives 7,282 Core octets,
checks all three canonical witness files (785 bytes), and proves each
original printed statement. The replay reuses the two previously
proved one-row signed matrix shapes for bounds and congruence. As in
the parent length audit, the original hypotheses, binder names,
claim, field path and measured length carry the semantic content.
The collapsed contradiction matrix alone cannot establish the claim.

[LoanForwardSample](LoanForwardSample.lean) checks the actual entry
points, sites, script order and ticket positions. The general theorem
is instantiated by `Lengths.ForwardExample.checked` in
[LoanForwardControls](LoanForwardControls.lean). For every pair of
eleven-byte arrays, `executed` proves the result of procedure 9
(`batch`), its execution and its trace after eight ordered writes.
The final left array has 101 at index 10 and 79 at index 2, the right
array has 197 at index 4, and every other byte is preserved.
[LoanForwardBatch](LoanForwardBatch.lean) constructs valid inputs for
every pair. [LoanForwardEvaluate](LoanForwardEvaluate.lean) proves
admission and the observation function for **all five** procedures on
every such pair.

The Lean controls reject a missing repeated store, reordered writes, a
flat rank, a missing ticket, an absent or wrong preceding call, a
different alias binder and a projected argument. Production rejected
both an out-of-range leaf and an out-of-range post-call assignment.
Changing a witness file was rejected with O0804. The ordinary and
locked releases verified independently and matched.

The [observer](observers/s1_vm.mkt) uses the production validator and
interpreter on the same Core file. Each procedure receives 256 devices
whose initial bytes vary at every position. All 1,280 replies returned
unit and one well-shaped device. Their 17,664 interpreter steps include
zero held dynamic contract checks. The driver compares the full input
and output octets against an independent expected update and the Lean
evaluator. This differential test is finite. The general argument for
all typed S1 entries is the theorem above.

The source observer, ordered inventory association, hashes for this
new release and pinned native tools retain their audit boundary.
The driver checks the Ofuda, artifact, complete receipt identities,
embedded checker traces and production matrices outside Lean.
The proof reads the Core and witness bytes in Lean. It does not derive
the Ofuda hash, full compiler correctness, general S1 soundness or
a correspondence with native machine code. This release remains S0.

## Replay

Use the same `prior` ownership bundle and `artifacts` root as the
parent summary audit. Include its report and the `forward` directory
containing `Forward/`, `observed.json.gz`, `interpreter.json.gz`,
`controls.json` and `report.json`. The [Makoto reader](loan_cases/src/summary.mkt)
checks the cost, identity and 44 input and output bytes of each row,
then emits the comparison with the Lean evaluator. Build Kamotsu from
this checkout or set `S1_LOAN_DRIVER` to an absolute path to a matching
`s1_loan_cases` binary. Offline reconstruction checks the recorded proof
and observations without executing Lean.

The historical packet names the producer at revision
`75826d8bebaf4d58fb26e4975809433e58be82864cdcf63fac33b1cf3953cb5f`.
The host measures `formal/lean/audit/NativeProof/interpreter_driver.py`
from that exact revision with `git show` and checks its SHA-256. In an
exported or shallow tree, supply the file in its original relative path
under `S1_HISTORICAL_SOURCE`. The observer of the archived trace,
`formal/lean/audit/S1/loan_forward.rs`, comes from the same revision. For
example, in a repository with the object,

```sh
export S1_HISTORICAL_SOURCE=$(mktemp -d)
git archive 75826d8bebaf4d58fb26e4975809433e58be82864cdcf63fac33b1cf3953cb5f \
  formal/lean/audit/NativeProof/interpreter_driver.py \
  formal/lean/audit/S1/loan_forward.rs | tar -x -C "$S1_HISTORICAL_SOURCE"
```

The host separately checks the digest of the current [observer](observers/runs.mkt),
its modules and its build script. It runs the Makoto interpreter. Its
`forward` and `counter` outputs matched the hashes of the archived
`loan_forward` and `loan_counter` traces. This qualification does not
execute a new interpreter observation during offline reconstruction.

```sh
audit=formal/lean/audit/S1/loan_lengths.sh
bash "$audit" --forward --bundle "$prior" --artifacts "$artifacts" \
  --check-report "$artifacts/forward/report.json"
```

For a clean single-worker replay use Lean 4.30.0 and leanchecker.

```sh
work="$(mktemp -d)"
nice -n 14 bash "$audit" --forward --bundle "$prior" --artifacts "$artifacts" \
  --report "$work/report.json" --emit "$work/sources"
cmp "$work/report.json" "$artifacts/forward/report.json"
```

For fresh production observations, add the frozen compiler, aggregate
observer and native trace harness used by the parent packets. The
self-hosted compiler builds the interpreter observer in a new directory. A
fresh run records the measured digest of the current observer. Check the two identities
before comparing all other report fields.

```sh
nice -n 14 bash "$audit" --forward --bundle "$prior" --artifacts "$artifacts" \
  --packet "$work/new" --compiler "$compiler" --observer "$observer" \
  --harness "$harness" --report "$work/fresh.json"
test "$(jq -r .inputs.production.interpreter.driver "$work/fresh.json")" = \
  f147ebb125f12a42015501010a157b08a0f2b1b0f9c31e869c56e6e29dd52866
test "$(jq -r .inputs.production.interpreter.driver "$artifacts/forward/report.json")" = \
  e8521bfa445a9b48fc152001f4e85c8002ed5bf3285dcbc5111ae5d94adc6bec
jq -S 'del(.inputs.production.interpreter.driver)' "$work/fresh.json" > "$work/new-fields"
jq -S 'del(.inputs.production.interpreter.driver)' "$artifacts/forward/report.json" > "$work/old-fields"
cmp "$work/new-fields" "$work/old-fields"
```

The recorded replay used the repeatable `--checked-dependencies DIR`
option for 216 earlier modules, matching source text and trusting their
previously checked objects. All eleven new modules are checked by Lean
and leanchecker. The assumption audit covers 223 theorem declarations and permits only `propext`,
`Classical.choice` and `Quot.sound`. A term dependency audit visited 11,548 declarations and also
excludes the twelve earlier simulation and prediction dependencies,
including a sensitivity test on the old residual condition.
