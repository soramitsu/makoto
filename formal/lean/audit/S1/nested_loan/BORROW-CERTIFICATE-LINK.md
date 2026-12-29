# Kernel-checked release identities for the final-index loan family

This extends [the certificate rehearsal](BORROW-CERTIFICATES.md) and
preserves its two evidence directories. Each release uses `makoto-linear/4`
and reports stage S0. These are six unreviewed rehearsals of one projected
program. The general language soundness and release assurance questions
remain open.

## Reproduction

Build the [Makoto observer](BORROW-CHAIN.md#reproduce) once and set
`S1_LOAN_OBSERVER` to its absolute path. Without this setting the host
builds the observer with the current Makoto toolchain before checking the archive.

Use the published nested-loan bundle root that contains `s1/nested`,
`s1/nested-indices`, `certificate`, `certificate-tags` and `certificate-link`.
Run the offline check from the repository root.

```sh
here=formal/lean/audit/S1/nested_loan
bash "$here/borrow_certificate_link.sh" --bundle "$bundle"
```

The offline command re-reads the original bytes, regenerates all Lean
sources and audited names, validates the earlier two reports, and checks
the identity report and dependency order of its replay logs. It uses this
source checkout, including the definition block and the Prelude file. The
[Makoto replay planner](observer/src/replay.mkt) rejects duplicate modules
and imports outside the current or earlier stages. The offline run uses
the prebuilt observer without running Lean or the native verifier. To inspect the
regenerated declarations, add `--emit "$fresh/lean"` with a new destination
directory. The command writes the Lean sources only after checking the reports.

The [Makoto renderer](observer/src/link.mkt) produces the seven groups
of Lean sources, including the audit of 285 declarations. It works from
the six ordered releases and their original goal text. It represents
Unicode statements as scalar lists and Ofuda fields as ordered JSON
fragments. The [chaining states](observer/link_states.json) are hints for
the historical proofs. The kernel must still prove both sides of each
split from the framed bytes. The [report reader](../../../../native/s1_borrow/src/links.mkt)
independently reconstructs each domain payload and recomputes every
identity. Run `sh "$here/observer/check.sh" "$bundle"` on a bundle
including `borrow-indices.json` to check the shared rebase renderer and
its altered-statement and fragment controls.

For a cold proof replay, put Lean 4.30.0 and the matching `leanchecker` on
the tool path. The following command builds all dependencies in a private
directory and runs the checker on every module. The earlier VM exercise
also runs as a regression check. Its result is absent from the premises of
the release theorems.

```sh
nice -n 14 bash "$here/borrow_certificate_link.sh" \
  --bundle "$bundle" --replay --jobs 2
```

To retain a new set of logs and the report, replace `--replay` with
`--save "$fresh/certificate-link"` and use a destination that does not
exist. The source, compiler and verifier rehearsal itself is reproducible
with the earlier certificate command.

The initial run reused 237 prerequisites after checking the complete
source bytes and rebuilt the last four. A second run rebuilt all
241 prerequisites and all 61 additional modules in an empty directory.
Lean and `leanchecker` passed both ways. The resulting reports matched
byte for byte, with SHA-256
`add6c6f5f7cfc2e6d8a93b099293537a3f340e65af5ec78ecfd37cd314571a96`.

## What is proved

[The release binding](BorrowCertLink.lean) uses a canonical JSON tree as a
witness. [The serialization proof](BorrowCertSerialize.lean) splits the
tree before and after the obligations array and checks its two groups of
eight rows separately. It reconstructs the original canonical encoder
equation for the entire Ofuda tree. The kernel equates the resulting packed
bytes to the same octets used for the tagged Ofuda hash. Injectivity of the
canonical encoding fixes the decoded manifest. The reader checks the
edition, stage, tool profile and rule, agreement of the build fields, zero
assumptions, no declared divergence, the closed summary, and 16 proved rows
with empty axioms and dependencies. It extracts Core, definitions, Prelude,
base, build, IDs, goals and evidence in release order.

Each release has a separate theorem proving the executable
`Identity.matchesAll` predicate true. The kernel equates the packed Core
to the input of the existing reception and execution proof. It hashes the
original Core, Prelude and definition bytes. It renders the rule-2 payload
of each original statement and the ordered release base with the exact
build label. It uses the existing kernel-checked evidence tags against
the file labels extracted from that same Ofuda. Both proofs and release
records use the same ordered certificate files. The length and little-endian packed
value determine the entire Core octet list, including trailing zeroes.
The theorem `exactPayloads` therefore fixes both Core bytes and evidence
bytes for any two valid bindings at one index.

[The row theorem](BorrowCertPosition.lean) retrieves any zero-based
position below 16. It recovers the statement ID, original text, goal and
file tags, serialized witness, its successful decoding and canonical
rendering, the witness base and the embedded matrix verdict. Positions 8
and 9 use the prepared field-slice decoder. The remaining positions use
the direct receipt decoder.

[The generator](observer/src/link.mkt) emits `BorrowCertLinked.lean` in
namespace `Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link`.
The theorem `allRows` supplies both the complete binding and the 16 row
results for each index below six. The theorem `exactRange` also excludes
every other natural index using the original bounds obligation. The kernel
rejects substituting another release's manifest, Core or Ofuda label and
reversing the ordered goal rows.

## Shared reductions and scope

The proof checks 222 tag bindings. Sharing identical payloads leaves the
following byte counts, before domain framing or SHA-256 padding.

| Domain | Bindings | Distinct payloads | Bytes in distinct payloads |
| --- | ---: | ---: | ---: |
| Ofuda | 6 | 6 | 45,018 |
| Core | 6 | 6 | 70,848 |
| Definitions | 6 | 1 | 726 |
| Prelude | 6 | 1 | 3,073 |
| Goal | 96 | 26 | 86,265 |
| Ordered base | 6 | 6 | 11,496 |
| Evidence | 96 | 96 | 26,958 |

Fourteen statements repeat across all six releases. The two varying
statements share their leading 80 framed SHA blocks for each statement
position. The Core files share 125 initial framed blocks. For every cut,
the kernel computes the chaining state from the exact prefix, proves
prefix equality for each release, checks the padded suffix, and joins
the reductions with [the SHA split theorem](../CoreVCNativeSHA.lean).
The state hints are untrusted. No theorem assumes collision resistance.
The assumption audit permits only the standard Lean principles
`propext`, `Classical.choice` and `Quot.sound`.

This checks the specified Lean digest algorithm on those concrete inputs.
Standards conformance of the algorithm, filesystem observation, and the
relationship between an archived statement string and the Lean parser's
elaboration of that text remain separate boundaries. The same checked
archive supplies the original strings and the propositions compiled in
the earlier inventory modules. The build label is an input to the ordered
base calculation. The theorem does not derive that label from the
compiler executable, prove source lowering, verify native machine code
or validate every metadata field in the release.
