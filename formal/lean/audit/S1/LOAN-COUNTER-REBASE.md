# Combined loan receipt replay

The combined program adds eight scalar goals to the sixteen goals in
`Index1`. This changes the ordered base in every witness. The old evidence
files all fail the new identity test. The new evidence files keep the
weights and every other decoded field of their predecessors.

The fixed combined Ofuda is
`sha256:dc076ac2e93e1e7d2f1db1336686fa4ad4d660d89c1571f469e85d5e0c91df2d`.
The parent Ofuda is
`sha256:4717f542ba1744b96420222ec3f273ac356826ad77c8eb914abc61286419bf16`.
The stage encoded by both manifests is S0.

## Scope

| Check | Measured coverage |
| --- | --- |
| Canonical Ofuda and packed Core | 9,916 and 17,510 bytes |
| Rule-2 statements and tagged goal identities | 24 ordered entries |
| Native evidence decoding, canonical rendering and tagged identities | 24 files, 7,242 bytes |
| Combined receipts compared to Index1 | First 16 files, 4,493 bytes |
| Rust observations and kernel arithmetic checks in this extension | 16 goals, 18 branches, 136 signed rows |
| Selector counts in those 16 | 9 direct, 5 bounds and 2 congruence |
| Profile selection in those 16 | 14 ordinary, 2 prepared field slices at positions 9 and 10 |

Import `LoanRebaseBound` from the generated proof tree. The namespace is
`Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link.Combined`.

* [LoanRebase](LoanRebase.lean) connects the original decoder to the
  combined decoder. `Rebased.shared` proves equality of the signed matrices
  before and after rebasing, equality of the decoded records after changing
  only the base, and success of the arithmetic calls. `Rebased.ordinary`
  and `Rebased.slice` require the corresponding verifier-selected preparation.
* The generated `LoanRebaseFiles` checks the 16 concrete pairs. Every pair
  uses the Index1 witness already checked in the
  [six-release proof](nested_loan/BORROW-CERTIFICATE-LINK.md). The new
  bytes pass the canonical renderer and decoder. The exact observed
  signed matrices, row positions and host calls are connected to those
  witnesses. `issued` routes all new files, `sameInventory` matches the
  actual propositions to Index1 and `closed` derives `Claims.Obligations 1`
  from the new replays. The independent observation script also requires
  equality of the raw declarations including carriers, binders,
  hypotheses and claims.
* `LoanRebaseSuffix` decodes files 17 through 24 under the new base.
  Each `decoded17` through `decoded24` uses the corresponding `file17`
  through `file24` and `scalar17` through `scalar24`. The scalar proofs
  consume these separately.
* `LoanRebaseLedger` checks the canonical bytes with the same Core JSON
  encoder used for the parent. It checks the 24 proved rows, the
  profile, the stage, the absence of assumptions and the identity fields.
  [LoanRebaseChain](LoanRebaseChain.lean) lets the kernel check long SHA-256
  reductions over the original Core in smaller pieces. Chaining-state
  hints are proved at each cut.
* [LoanRebaseBound](LoanRebaseBound.lean) combines these checks.
  `baseFromStatements` and `baseFromReceipts` recompute the same base
  from the rule-2 hashes and the decoded certificate headers. The base
  covers the ordered identifiers and goal tags along with definitions,
  kernel build, prelude and empty support. Evidence tags are checked
  separately. `position` provides the decoded file and matching
  fields at any zero-based position below 24. `loanAt` proves replay and
  rejection of the stale file at every position below 16. `bound` bundles
  both with the original Index1 publication. `packed` connects the new
  Core octets to the packed Core used by the combined execution proof.

The trace harness exports an older constant in `expected.profile`. The
proof selects the profile from the Ofuda and actual witness bytes. The
comparison requires the entire trace to match the parent after replacing
`expected.base`. It compares the canonical witness octets after the same
base substitution. The nine controls change the base, claim, multiplier,
coefficient sign, host call, profile, preparation flag, selector and file
position.

The theorem is specific to these releases. Reading files, obtaining the
Core and raw declarations from the production tools, and observing Rust
execution remain external. The arithmetic proof checks the selected rows
and the corresponding concrete propositions. General correctness of the
Rust translation and the bootstrap interpreter remains outside the result.
The proof uses the existing Lean implementation of the tagged SHA-256
function. Standard conformance of that implementation remains external.
No collision-resistance hypothesis or successful VM hash test is assumed.

## Reproduction

Set `prior` to the extracted bundle with its `ownership` directory, or
directly to the ownership directory. Set `artifacts` to the directory
containing `combined` and `rebase`. From the project root, reconstruct
the parent and new sources and compare the pinned report offline.
The [shared certificate renderer](nested_loan/observer/src/certificates.mkt)
also supplies the expected receipt identities and replay expressions.
Use a Kamotsu built from this checkout or set `S1_LOAN_OBSERVER` to the
absolute path of a matching `s1_loans` executable.

```sh
audit=formal/lean/audit/S1/loan_counter_rebase.py
python3.12 -OB "$audit" --bundle "$prior" --combined "$artifacts/combined" \
  --observed "$artifacts/rebase/observed.json.gz" \
  --check-report "$artifacts/rebase/report.json"
```

To run the kernel checks, put Lean 4.30.0 and leanchecker on the search
path. Use a fresh work directory. This command compiles the complete
source closure with one worker and checks every new theorem for
dependencies outside `propext`, `Classical.choice` and `Quot.sound`.

```sh
work="$(mktemp -d)"
nice -n 14 python3.12 -OB "$audit" --bundle "$prior" --combined "$artifacts/combined" \
  --observed "$artifacts/rebase/observed.json.gz" --report "$work/report.json" \
  --emit "$work/sources"
cmp "$work/report.json" "$artifacts/rebase/report.json"
```

For the incremental replay, add `--checked-dependencies "$checked"`.
The directory must contain the 264 previously checked parent sources
and their Lean objects. The script compares every source before using
the objects. This mode trusts the prior objects and recompiles the 20
new modules. The recorded replay used previously checked parent objects.
Its dependency audit covered 402 theorem declarations.

To repeat the Rust observation, replace the archived `--observed`
argument in the replay command with
`--observed "$work/fresh.json.gz" --harness "$observer"`. Use the pinned
native proof test harness used by the original six releases. The script
runs it once per loan receipt on a disposable copy and supplies the
combined release evidence. It compares canonical uncompressed trace
data, allowing different gzip representations.
