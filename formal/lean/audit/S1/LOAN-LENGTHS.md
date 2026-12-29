# Array bounds from Ukehi to S1 execution

The new proofs have two entry points. `Lengths.release` checks a class
of procedures with any number of literal byte stores.
`Lengths.Use.released` connects the first 16 receipts of the combined
24-obligation release to the nested procedures. Both are in
`Makoto.S1.Loans.Nested.Borrow`. The new native releases remain at S0.

## General checks

[LoanLengthsPath](LoanLengthsPath.lean) resolves a local followed by
zero or more declared struct fields to a fixed array. It rejects a
repeated field name within a selected declaration. For every valid
frame with a live root, the view exists and its measured length equals
the declared dimension. This covers every element type, array length
and record depth supported by the typed semantics.

[LoanLengthsSource](LoanLengthsSource.lean) reads the actual inventory
syntax of integer comparisons with `Makoto.Seq.len`. Each required
width equality must be a hypothesis or occur inside positive
conjunctions. Equalities to earlier binders are explicit, oriented
steps. The recognizer follows at most 128 levels of projections or
conjunctions. It accepts canonical natural numerals. It rejects
missing facts, mismatched names, duplicate binders, wrong dimensions,
changed comparison strictness and index equality at a strict bound.
It checks the comparison before replaying the native one-row shortcut.
The signed constant row by itself cannot establish this comparison.

[LoanLengthsGate](LoanLengthsGate.lean) checks the module, procedure,
statement number, ordinal, local name, version, field spelling,
literal and bound. It uses a zero-shadow source name. A store advances
the root version and a call advances the roots of exclusive loans.
`executed` proves success of the actual S1 command, preserving frame
typing and the loan invariant. Slot suitability, literal representation,
and the ordering of range endpoints are checked separately.

[LoanLengthsProgram](LoanLengthsProgram.lean) parses the complete
unit-returning graph accepted by its store checker. Each check must
feed the exact index slot and place used by the following literal
byte assignment. The check propagates occupied slots and versions
without an input frame. For every initial state satisfying `Starts`,
`run` gives an execution history with immediate readback after each
store. Later assignments can overwrite an earlier value.
[LoanLengthsEdits](LoanLengthsEdits.lean) proves that untouched roots
retain their original values. `release` gives `Sequence.Entire` for
every successful projection of the same bytes. This includes
termination, safety and the final frame in the sequence semantics.

[LoanLengthsCalls](LoanLengthsCalls.lean) handles arbitrary sequences
of local commands and ranked calls. For each nominated fixed-length
site the residual omits the comparison to the array length. The
theorem `Calls.entire` restores it using the static check and the
current typing invariant, then proves the weakest preconditions
across calls and continuations. This general result requires both
`Certified` and `Remaining`. The latter still checks other commands,
well-formedness of the selected slots and literals, call arguments,
rank, and the continuation under the existing return predictor.
The predictor still simulates child calls. The combined instance
proves both conditions for every input.

## Combined release and index family

[LoanLengthsAll](LoanLengthsAll.lean) derives `Sequence.Covers` and
`Sequence.Entire` from `Claims.Obligations k` for arbitrary natural
final indices. [LoanLengthsClaims](LoanLengthsClaims.lean) applies
all sixteen original quantified claims with proofs of their full
antecedents on the represented bytes. In particular, the intermediate
records reflect the first returned value, flag store, indexed store
and second returned value in order.

| Original positions | Use at runtime |
| --- | --- |
| 1, 2 | Index zero in the two nonempty helper slices |
| 3–7 | Both range endpoint orders, upper bounds and the intervening single index in fan |
| 8–10 | Exclusion of the single destination from the window and both positive length preconditions of put |
| 11–13 | The intermediate relay store, final destination and read from the other field |
| 14–16 | Dispatch indices and their required inequality |

[LoanLengthsTransport](LoanLengthsTransport.lean) derives successful
`advance` and `execute` steps from source inequalities and agreement
with actual lengths. It also converts integer disjointness and
positive length facts to runtime checks.
[LoanLengthsUse](LoanLengthsUse.lean) and
[LoanLengthsOuter](LoanLengthsOuter.lean) instantiate those lemmas
at the actual arguments, projections, slots and source sites.
In the model the standalone helper can receive lists longer than
2^64−1. Its quantified source domain excludes those inputs. The proof
uses the existing local dynamic argument for that case. Every call
from fan supplies two-element slices.

[LoanLengthsFamily](LoanLengthsFamily.lean) proves that a published
Core with the checked receipts and these execution guarantees exists
exactly for k below six, using the six archived releases. The converse
applies the real write claim at initialized rows and excludes even
unrepresentable natural indices. No bound on k is needed to start
the argument.

In the combined instance, generated `LoanLengthsMerged` proves
the exact Core projection against the octets authenticated by
[LoanRebaseBound](LoanRebaseBound.lean). It selects procedures
0–8 and the empty main at 11, renumbering that main to 9. It proves
the projected graph is `series 1`. Positions 4, 5, 7, 11, 12, 13 and
14 also pass the generic static route directly on the released
bounds and congruence witnesses. The raw inventory entries are emitted
as Lean data. Each original theorem is proved using the positively
located width equality, with an explicit alias step where needed.

[LoanLengthsMeaning](LoanLengthsMeaning.lean) proves the runtime
meaning of those facts for a live root or a whole-root exclusive
return. [LoanLengthsAliases](LoanLengthsAliases.lean) proves that for
every legal relay input the value of `x4_p` is the actual referent
`cw6_0` returned by the second call. This equality and the projected
lengths still hold at the read after installing the destination index.
The eight scalar receipts are authenticated by the parent packet.
Their arithmetic and mixed caller semantics are outside this check.

## Additional production examples

The driver builds disposable packages with frozen tools, an empty
tool search path and the evidence cache disabled. It verifies both
ordinary and locked releases and compares locks, images, Ofudas and
witnesses. Each receipt has its own production observation with
the original statement and signed arithmetic data.

| Program | Core bytes | Receipts | Specialized checker |
| --- | ---: | ---: | --- |
| Single | 3,063 | 1 | Accepts index 256 in an array of 257 |
| Deep | 4,658 | 3 | Accepts repeated stores below three named fields |
| Pair | 4,267 | 3 | Accepts alternating stores to two independent roots |
| Flat | 3,908 | 3 | Refuses the two direct arithmetic witnesses |

All four are valid native releases. Flat exercises the boundary of
the shortcut route. Its second and third direct witnesses decode
canonically and fail the selector test. The three positive graphs
have seven accepted stores and seven original quantified proofs.
The first Flat store supplies an eighth accepted shortcut in isolation.
The driver compares all ten recorded host calls with the signed rows.
The two direct control witnesses have no new mathematical soundness claim
here. Other controls include stale and empty witnesses, removal of
a required source fact, and semantic changes to the source syntax.
Fresh production checks also require an error on index 257 and refusal
of a changed evidence file.

## Replay

From the repository root, set `prior` to the extracted ownership
directory or its enclosing bundle. Set `artifacts` to the directory
containing `combined`, `rebase` and `lengths`. This command checks
the pinned reports, ordinary inputs, evidence, decompressed traces,
proof sources and theorem audit without executing Lean or rebuilding
the releases. Use a Kamotsu built from this checkout. To reuse already
built readers, set `S1_LOAN_OBSERVER` and `S1_LOAN_DRIVER` to the absolute
paths of `s1_loans` and `s1_loan_cases`, respectively.

```sh
audit=formal/lean/audit/S1/loan_lengths.sh
bash "$audit" --bundle "$prior" --artifacts "$artifacts" \
  --check-report "$artifacts/lengths/report.json"
```

For a clean kernel check, put Lean 4.30.0 and leanchecker on the
search path. The driver uses a single worker.

```sh
work="$(mktemp -d)"
nice -n 14 bash "$audit" --bundle "$prior" --artifacts "$artifacts" \
  --report "$work/report.json" --emit "$work/sources"
cmp "$work/report.json" "$artifacts/lengths/report.json"
```

The incremental option `--checked-dependencies DIR` can be repeated
to locate previously checked Lean objects. The recorded replay
used this option for the 284 parent modules after checking each source.
It trusted those prior objects. It compiled and independently checked
all 23 new modules, including five generated modules. The assumption
audit checked 643 theorem declarations and permits only `propext`, `Classical.choice` and `Quot.sound`.

To repeat the four native qualifications as well, add the following
arguments to the kernel command, choosing an unused packet directory.

```sh
--packet "$work/lengths" --compiler "$kamotsu" --observer "$inventory" --harness "$harness"
```

The binaries must match the pins in [the release checks](open_cases/src/actions.mkt) and
`nested_loan/observer/observations.json`. The harness has the older
constant profile in its diagnostic expected record. Actual profile,
selection and canonical wire data come from the released bytes.

## Remaining trust

The general semantic checks require the indicated typed Core
projection and initial frame model. The generic ticket checker
consumes an expected identity and raw syntax. It does not derive a
digest from an arbitrary expression. For the combined release the
parent proves the ordered identities in Lean. The association of
the observer's syntax with the Ukehi statement printer is still an
external check. For the four new samples the Makoto release reader
recomputes release and evidence identities. Lean checks Core
encoding and projection, canonical evidence and the positive
receipt replays. Full digest reduction of those additional release
manifests is outside this packet. Production parsing, the frontend,
the observer and native code generation remain trusted. This work
does not cover unrestricted control flow, destructors, every
numeric selector or whole-language S1 soundness.
