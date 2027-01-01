# Signed scalar source checks

Run the entry points in `formal/lean/audit/NativeProof` with the exact
source closure of a verified Norito release. The commands expect the
matching evidence directory alongside the Ofuda.

```sh
bash signed_bounds.sh --package PATH --ofuda FILE
bash raw_bound_facts.sh --package PATH --ofuda FILE
bash length_bounds.sh --package PATH --ofuda FILE
bash contextual_receipt.sh --package PATH --ofuda FILE
bash contextual_closed.sh --package PATH --ofuda FILE
bash countdown_domain.sh --package PATH --archive FILE
```

The shell builds disposable reader packages and requests original source
data from the [observer of the proof checker](../../../../../toolchain/nativeproof/observe).
Set `KAMOTSU` to a compiler from this checkout and `MAKOTO_SEED` to a
bootstrap compiler for the observers. For a prebuilt setup, supply
`--harness FILE` for a finished observer, `--lean-bin DIR` and
`--lean-path DIR`. The bounds and contextual commands also take `--runner FILE` for
a program that answers like [kernel_runner](../production/kernel_runner.mkt). `RECEIPT_IDENTITY`,
`KERNEL_MODEL` and `SCALAR_SOURCES` select existing reader binaries.

The independent identity reader recomputes all released goal and evidence
addresses in order. The kernel reader extracts the four embedded routines
from the pinned Core. Lean checks the typed bodies, their erased versions,
the ABI and a wrong-tag mutation. The scalar reader matches the original
source terms before rendering the corresponding Lean proof and controls.
Each generated module passes through Lean and leanchecker.

On the 2,747-goal signed archive, this covers four shifts, two quotient
premises and 80 exact and 16 minimum length receipts among 365 bounds
certificates. The two known signed definition revisions have separate
site inventories. The proof search and the source-to-Core compiler remain
outside the scope of these source checks.

## Fast reader regression

Run `bash scalar_sources/test.sh` from the same directory. The fixture
contains the framed kernel and fourteen selected, content-addressed evidence
objects from the 2,747-goal archive. The observer and manifest excerpts
omit unrelated declarations and statements. The length excerpt uses a
zero definitions digest to exercise the structural screen on an incomplete
set. A negative check restores the known digest and requires the missing
sites to be detected. The recorded hashes cover the original generators'
Lean output, slot indexes and kernel term.

This fixture checks byte generation and refusal behavior. Full identity
verification and theorem replay require the release commands above.

The contextual checks select 16 failed-writer statements and 217 closed
examples among 433 contextual receipts. Writer controls include the field
read, the alias, the taken branch and the original call arguments. The
closed audit changes a definition and a proposition separately and checks
that the release identity rejects both. It prepares groups of up to 48
propositions and also renders the individual files for isolating any
remaining proof-search failures.
