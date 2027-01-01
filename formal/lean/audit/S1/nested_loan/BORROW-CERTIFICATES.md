# Native certificates for nested loans

This extends [the ranked call audit](BORROW-CHAIN.md) with a direct
certificate check for the final write in `relay`. Each of the six in-range
literals has a separate compiler release. Each release has 16 original
Ukehi statements and 16 serialized native certificates. The first two
calls to `fan` operate on nested fields before the final indexed write.

The release profile is `makoto-linear/4`. These are unreviewed local S0
rehearsals. The statements are about a projected Core program and its
S1 semantics. The fixture has an empty `main`. The execution result applies
to the ordinary procedures on every legal starting frame.

## Reproduction

Build the [Makoto observer](BORROW-CHAIN.md#reproduce) once and set
`S1_LOAN_OBSERVER` to its absolute path. Without this setting the host
builds the observer with the current Makoto toolchain before checking the archive.

Use the indexed source, Core and inventory files from the ranked call
audit. Set `bundle` to the published directory containing `s1/nested`,
`s1/nested-indices`, `certificate` and `certificate-tags`. Run from the repository root.

```sh
here=formal/lean/audit/S1/nested_loan
bash "$here/borrow_certificate.sh" --bundle "$bundle"
```

This default check runs offline. Build Kamotsu from this checkout. The
[native reader](../../../../native/s1_borrow/README.md) checks the archived
bytes and reconstructs the proof requests. The adapter uses Bash and jq.
The [Makoto renderer](observer/src/certificates.mkt) receives the observed
Core, raw certificate bytes, statements and host calls. It emits the
kernel and four witness groups, the exact signed rows, six pairs of Core
and receipt modules and the audit of 393 conclusions. It checks the raw
certificate bytes against their decoded fields before emitting the
receipt proofs. Set `KAMOTSU` to a matching build from this checkout or
`S1_LOAN_OBSERVER` to a prebuilt `s1_loans` binary. The adapter calls
the independent Core declaration and projected hypothesis printers.

The [Makoto observer](observer/src/observations.mkt) computes release
labels from the source, Core, Ofuda and artifact bytes, compares the
ordered lock entries and checks both pairs of build and verifier records.
It reconstructs each certificate from the recorded goal, selector and
weights. It checks binder order, the original hypotheses, direct lowering
graphs and matrix dimensions. The independent receipt, field-slice and
signed-matrix readers still check the original declarations, prepared
goals and host calls. The Makoto readers decode TOML and gzip.
The adapter runs the compiler and trace harness and submits all six
re-tagged witnesses to the independent verifier during a new production run.

The [Makoto replay planner](observer/src/replay.mkt) follows the reviewed
Lean imports, preserves first-visit order, and checks each log for missing,
repeated or premature module checks. For a fresh replay `s1_package`
schedules ready batches and writes every source once. The adapter
runs Lean and `leanchecker` on a complete batch before starting the next.
Run `sh "$here/observer/check.sh" "$bundle"` on a bundle with
`borrow-indices.json` to exercise import, scheduling and log mutations.

It recomputes the tagged digests, releasable source edits, ordered goal
inventories, certificate bytes, matrix dimensions, host argument vectors,
control mutations, Lean source hashes and audit names. It checks the
archived logs and file inventory against the regenerated manifest. The sibling
`certificate-tags` directory, when present, also requires a matching
ordered tag table, proof source list and audit names. The check does
not rerun Lean or the native verifier.

To replay the proofs, place Lean 4.30.0 and its matching `leanchecker` on
the tool path. This uses a fresh proof directory. Each worker uses one
Lean thread.

```sh
bash "$here/borrow_certificate.sh" --bundle "$bundle" --replay --jobs 2
```

For a complete production qualification, set `tool` to the frozen
`kamotsu` executable and `observer` to the matching native proof test
harness. The two executable SHA-256 pins are in
`certificate/observed/tools.json`. The six historical Ofuda IDs are
pinned in [the observation plan](observer/observations.json). Use a fresh
output path and the same source checkout and Lean installation.

```sh
tmp="$(mktemp -d)"
bash "$here/borrow_certificate.sh" --bundle "$bundle" \
  --kamotsu "$tool" --harness "$observer" --jobs 2 --save "$tmp/certificate" \
  --save-tags "$tmp/certificate-tags"
```

This rebuilds the six packages separately with one native job, the
evidence cache disabled and an empty executable search path for each
native invocation. Each ordinary and locked build runs an independent
`verify --unreviewed` process. The two locks and all release bytes must
match. The harness exports one trace per receipt through
`native_proof::audit::export`. Its historical `expected.profile` field
is fixed to an earlier profile string. The audit uses the release profile
and each actual witness profile and preparation flag.

Both pinned executables are the recorded Rust programs, and the script
refuses others. A record of a new release uses the
[Makoto proof observer](../../../../../toolchain/nativeproof/observe/observe.sh)
and needs its own plan with new pins.

## Evidence and theorems

The immutable signed rows and multipliers agree across the six releases.
The original statements vary at two positions, which changes the ordered
base and consequently every certificate. Shared arithmetic proofs are
instantiated with each file's identity. Across the 96 certificates,
26,958 witness bytes give 108 checker calls over 816 signed rows,
of which 180 have nonzero weight.

| Positions per release | Translation | How the source claim is established |
| --- | --- | --- |
| 1, 2 | direct | The corresponding positive-length assumption is already present. |
| 3, 6 | direct | Check the constant lower endpoint inequality. |
| 4, 5, 7, 11, 14 | bounds | Use the exact field or array length equality from the quantified input and check the endpoint. |
| 8, 15, 16 | direct | A counterexample would satisfy all 22, 7 or 12 signed rows of a refuted branch. |
| 9, 10 | prepared field slice | Use the selected field length and both 21-row branches for each slice. |
| 12, 13 | congruence | Transport the length across the actual post-call record equality and check the index. |

The eleven simplified leaves per release each carry one negative constant
row, with any remaining coefficients zero. Those rows alone cannot justify
the source simplification. [The judgment](BorrowCertJudgment.lean)
establishes these reductions directly from the corresponding printed
premises. [The row proof](BorrowCertRows.lean) covers disjointness,
dispatch bounds and the two field-slice claims. [The replay](BorrowCertReplay.lean)
requires the original typed decoder, canonical wire equality, expected
identity, profile route, selector, branch count and ordered kernel checks.
[The reuse lemma](BorrowCertReuse.lean) shares only the arithmetic
subproof across files. The specialized leaves call
[the field-slice reader](../../NativeProof/FieldSliceReceipt.lean).

The [Makoto generator](observer/src/certificates.mkt) includes each exact input
Core byte vector, the actual quantified conjunction for that release,
the expected identity table and every individual witness byte. They
establish canonical encoding, actual decoding and acceptance for every
file. The printed conjunction must be definitionally equal to
`Claims.Obligations k`. Each packed signed matrix and each corresponding
Rust host call is compared with the observation. The embedded checker
is projected from the same pinned kernel Core in all 96 traces.

[The family theorem](BorrowCertFamily.lean) provides a concrete checked
record for every natural number below six. For any record with
`Issued k e b`, the theorem `checked` yields all sixteen quantified
claims. Combining this with the observed Core for the same index yields
the S1 verification conditions and the total execution conclusion,
including the separate interpreter and permitted restoration orders.
For all `k ≥ 6`, `destinationRefused` rules out acceptance of obligation 12
under this audit for arbitrary witness bytes and expected identities.
`exactDomain` characterizes existence of a record satisfying the proof
conditions for every natural index.

The base run checks 226 Lean modules with `leanchecker` and follows the
transitive assumptions of 394 named conclusions. The allowlist is
`propext`, `Classical.choice` and `Quot.sound`. The proof tree and
conclusion list are regenerated from the checkout. See
`certificate/report.json` for source digests, per-goal evidence IDs,
matrix and host digests, and totals. The three replay lists are
`support.log`, `certificates.log` and `digests.log`. Each
`observed/IndexK` directory contains the original lock, artifact, Ofuda,
evidence directory, compressed observations and both verification records.

## Tagged evidence names

[BorrowCertTags.lean](BorrowCertTags.lean) and the
[generated tag proofs](observer/src/tags.mkt) add 15 modules and 107
named conclusions for a combined 241 modules and 501 conclusions.
Each of the 96 distinct evidence byte arrays is the exact term already
used by the acceptance proof. The kernel reduces the S1 SHA-256
implementation on the `makoto.evidence.v1` domain, one zero byte and
the witness payload. This covers 28,782 bytes including the domain
frames. The resulting lowercase hexadecimal string must equal the
Ofuda label with its `sha256:` prefix.

The [proof generator](../../../../native/s1_borrow/src/render.mkt) passes the exact bytes in Ofuda order
to the Makoto observer. It recomputes every domain-separated hash and
emits twelve groups of eight proofs, the catalogue and its audit. Use a
Kamotsu built from this checkout, or set `S1_LOAN_OBSERVER` to the absolute
path of a matching `s1_loans` executable. The [focused test](observer/check.sh)
also checks all generated sources on 96 synthetic witnesses, altered batch
sizes, invalid hexadecimal data and duplicate theorem names.

`Tags.authenticated` gives a proven release and the full ordered
evidence name list for each in-range index. `Tags.position` recovers
the 32-byte digest for any corresponding file and name. Two concrete
kernel checks reject switching the tag to the Core domain or appending
one space to the destination witness. The argument uses no digest
injectivity assumption.

The separate `certificate-tags/report.json` includes all six lists,
the additional source and theorem digests, and links to the base
proof inventory. To generate just this report and its logs from an
existing certificate archive, use a fresh output path. This command
also replays the underlying proof modules.

```sh
tmp="$(mktemp -d)"
bash "$here/borrow_certificate.sh" --bundle "$bundle" \
  --save-tags "$tmp/certificate-tags" --jobs 2
```

## Independent checks and trust boundary

[Identity.linked](BorrowCertIdentity.lean) specifies what the extra
runtime calculation checks. [The Lean VM](BorrowCertIdentityCheck.lean)
reads the actual Ofuda bytes and uses the S1
[SHA-256 implementation](../CoreVCNativeSHA.lean) for Ofuda, Core,
definitions, prelude, each rule-2 statement, ordered base and evidence
identities. The packed Core and all witness bytes must agree with the
kernel-checked release record. The evidence hashes also have the separate kernel proofs above.
Concrete Ofuda, Core, definitions, Prelude, goal and ordered base
hashes use the runtime cross-check. The kernel checks the conditional
linking theorem, certificate bytes, arithmetic and original formulas. The VM log records five rejected changes per release
to prelude, definitions, statement order, evidence order and build ID.

[The Lean controls](BorrowCertControls.lean) include canonical zero
weights, a trailing byte, wrong slice and reordered inputs. The family
file also checks a changed ordered base with the same ID and goal.
`observed/controls.json` records six independent native verifier tests.
Each changed file is re-keyed under its own correct digest and the Ofuda
reference is updated, leaving exactly the referenced files. The verifier
must reject the intended obligation with K0402 for zero weights,
opposite-slice weights, trailing whitespace, a different release base,
a different ID or absent preparation.

The compiler frontend, Ukehi generation, observer, fixture and evidence
readers, release packaging, SHA implementation and the connection of the
lowered checker to the production interpreter remain trusted where used.
The reductions above are specific to the observed statements. This
does not prove the general Rust selector algorithm, arbitrary ownership
or destructor semantics, source elaboration, or machine-code execution.
The ranked nested-call restrictions in [the earlier audit](BORROW-CHAIN.md)
continue to apply.
