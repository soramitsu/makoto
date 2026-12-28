# Linking private counters to release bytes

[Issuance.execution](LoanRecognizeRelease.lean) has one premise,
`read label stream = some shape`. The caller supplies the expected tagged
Ofuda digest separately. The stream contains Ofuda, Core, definition and
prelude octets, the ordered ID and statement strings, and the raw evidence
files in that order.

For any successful read, Lean establishes a unique Core program, its
[recognized shape and execution guarantees](LOAN-RECOGNIZE.md), and
[one linked record per position](LoanRecognizeReleaseRows.lean). For every
input byte, four arbitrary seven-byte rows and every legal writeback order,
the private counter at index 9 returns the input as a 16-bit value and
produces the specified array writeback and final frame. The execution
proof uses the recognized Core. It requires no externally supplied program,
loop fragment, width, syntax fuel or premise about the truth of the
statements.

The [reader](LoanRecognizeReleaseIndex.lean) parses an Ofuda at depth
64 and Core at depth 256. It checks canonical encoding, S0 edition 2027
headers, the native version 4 profile and matching build fields, Ukehi
rules 2, zero assumed and open obligations, nonempty proved rows and
empty assumption and dependency lists. It checks the tagged identities
of Ofuda, Core, definitions, prelude, ordered base, every statement and
every evidence file. At each position the canonical decoded certificate
has the corresponding ID, goal and base, with an original or field-slice
selector. IDs and evidence keys cannot repeat. The theorem `separate`
proves that the combined reader succeeds exactly when the standalone
Core byte reader gives that shape and the ordered receipt check succeeds.

For fixed Ofuda bytes, any accepted replacement preserves the manifest,
ID order, statement digests and file digests. `bases` derives the same
ordered base from the statement digests and from the decoded certificates.
[The controls](LoanRecognizeReleaseControls.lean)
prove rejection of a transposition of the first two statements or files,
different Core, prelude or definition tags, and concrete cross-release
Core substitutions. These proofs use no hash injectivity assumption.

## Two releases

| Counter | Ofuda bytes | Core bytes | Evidence bytes | Rows | Syntax fuel | Extra locals |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Nested](LoanRecognizeReleaseEarlier.lean) | 10,843 | 19,581 | 8,283 | 27 | 13 | 2 |
| [Grouped choice](LoanRecognizeReleaseLatest.lean) | 11,462 | 20,200 | 9,114 | 29 | 16 | 3 |

`earlierInspection` and `latestInspection` close the byte checks with
explicit canonical JSON trees. The proofs verify the encoding of each
tree against the complete original octets. The raw JSON parser's success
on these two inputs is separately checked by the [Lean VM](LoanRecognizeReleaseVM.lean).
The VM also rejects 27 changes per release. These include 16 input or
label substitutions, seven edited headers with recomputed Ofuda digests,
and four changed receipts with recomputed evidence and Ofuda digests.
Those four change the first ID, profile, base or goal.

`earlierComplete` joins the 27-position result to the prior checked
contracts. For the 29-position release, the [driver](loan_loops_receipt.py)
generates Lean declarations from the actual files and 29 production
verifier observations. It reuses 16 borrowing and five scalar statement
identities. Lean checks eight additional statement hashes, every new
receipt hash, the ordered base, Core and Ofuda. Intermediate SHA-256
states are supplied as hints. Lean proves both sides of every split.
The [Makoto binder](loan_cases/src/binding.mkt) emits the 24 support
modules. The [receipt reader](loan_cases/src/receipts.mkt) checks the
571 signed rows and reconstructs all 13 scalar runs. The
[active-row generator](loan_cases/src/support.mkt) uses the original
premises for both releases, including the two unreachable branches.
To stay within the kernel memory budget, the [payload proof](LoanRecognizeReleasePayload.lean)
rewrites the ordered base to a stream of UTF-8 bytes and proves agreement
with the original JSON renderer for every manifest.

* Positions 1–16 rebase the earlier index-1 receipts. The audit compares
  18 invocations, 136 signed rows and 30 nonzero weights, then uses the
  16 position-specific replay proofs.
* Positions 17–29 supply 19 direct invocations, 571 signed rows and 63
  nonzero weights. Lean checks all 13 arithmetic runs and equality of the
  invocations after dropping zero-weight rows. Eight statements use the
  remaining signed rows with explicit proofs from their original premises.
  Positions 18, 20 and 29 follow directly from premises. The two impossible
  paths at positions 23 and 24 have explicit contradictions.
* `statements` elaborates the authenticated text and proves every
  proposition. `reachable` assembles the eleven premises that the
  execution proof consumes. `viaReplay` applies those premises to
  the grouped-choice execution theorem. `accepted` combines this result
  with `latestComplete`, receipt rebasing and the arithmetic runs.
  The dependency walk excludes the earlier grouped-choice scalar proofs
  from this derivation and excludes both impossible paths from
  `reachable`. The general execution theorem uses neither of the two
  concrete release proofs.

The audit checked 748 theorem declarations across the 57 new proof
modules. It permits only `propext`, `Quot.sound` and `Classical.choice`.
Four transitive dependency checks required 12, 22, 11 and 41 named
dependencies respectively and excluded 5, 13, 15 and 15 alternatives
for `execution`, `statements`, `reachable` and `accepted`.

## Scope

The generic test establishes identity, structure and the private-counter
execution guarantee. It does not independently derive the right goals or
classes from arbitrary source, verify arbitrary arithmetic witnesses, or
prove each `proved` status true. The extra replay proofs above concern
these concrete statements. The build and release digests are identity
checks. Signatures, publication policy, completeness of the Rust observer,
source lowering, invocation from main and machine code remain outside
these theorems. Both releases remain at S0.

## Reproduction

From the checkout, set `evidence` to the folder containing `observed.json.gz`
and `report.json`. With Python 3.12, the following regenerates all proof
inputs, compares the two pinned releases and checks the recorded result
without running Lean, Rust or the verifier. Add `--emit "$fresh"` to write
the reconstructed source closure and audit scripts to a new directory.

```sh
pack=target/services-02/qualification-sail-20261221
packet=target/services-02/qualification-dispatch-20261221
check_counter_release() {
  python3.12 -OBS formal/lean/audit/S1/loan_loops_receipt.py --stage issuance \
    --bundle "$pack/s1" --dispatch "$packet/s1" "$@"
}
check_counter_release --archive "$evidence"
```

With Lean and leanchecker 4.30.0 on PATH, choose a fresh directory for
`work`. The following rebuilds the 586 parents and 57 additional proof
modules, checks the proof dependencies and allowed assumptions, and
runs the byte controls. The measured macOS run used a stack limit of
65,520 KiB.

```sh
ulimit -s 65520
check_counter_release --work "$work" --jobs 2 \
  --observed "$evidence/observed.json.gz"
cmp "$work/report.json" "$evidence/report.json"
```

For a new trace capture, replace `--observed FILE` with `--harness FILE`
pointing to the frozen native observation harness. For incremental
replay, add `--checked DIR` with the earlier recognizer's source and
object tree. The measured extension run used this option's trust model,
matching the source of each earlier module before reusing its checked
object. It compiled and independently rechecked each new module.
