# Flow and exception evidence

The [Makoto reader](src/main.mkt) derives the expected six counters from
the authenticated IR report. A fresh [flow run](../semantics_ir.md#reproduce)
executes [the independent Lean table reader](../SemanticsCheck.lean) and
checks its output before replaying the four flow modules and twenty false
claims.

For the exception ABI, the reader checks the target layout, C enum, Lean
constructor order and an LLVM store through the pointer to field zero of
each constructor. It copies the corresponding generated C definitions into
[the probe](../semantics_abi.c). The host authenticates and decompresses
the listing and runs Clang and Lean for fresh evidence.

The reader checks the old source hashes and compares dependency logs with
292 cold replay records. The reached-call check requires a disjoint
contribution from each of the link, pending, ABI and reached stages, an
exact 293-module transcript and twelve audited declarations. Each changed
proof must fail inside the corresponding theorem on the first diagnostic
for the changed file. [The later refinement](../semantics_threaded.md)
explains the unsatisfied premises of the earlier proofs.

[The pinned cases](cases.json) include the original twenty flow and seven
ABI controls, five proof edits, and issued and current driver identities
for the body, threaded and flag reports. New runs record the current identities.
The body and threaded reports have room for one digest. It covers the names and
digests of all files that `current` lists for the driver.
The archive path accepts an issued identity only after checking the active
files. Both paths reconstruct all other fields.

From the checkout with a matching Kamotsu, run

```sh
sh formal/native/reconciliation/semantics_records/test.sh
```

The test uses a small IR fixture and controlled transcripts. Reproducing the
original evidence requires the model, compiler and proof inputs listed in
[the full commands](../semantics_ir.md#reproduce).
