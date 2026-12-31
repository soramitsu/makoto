# Erased assertions and lemma calls

Run `sh formal/native/s1_erased/test.sh` for the transport and negative
fixtures. Use a Kamotsu built from this checkout. Pass an executable as
the first argument to test an existing build.

The [native replay](../../lean/audit/S1/data_erased.sh) needs the pinned
Lean, a matching makotoc, the Echo Core and an offline Cargo cache.
See the [reproduction command](../../../docs/native-proof-tasks.md#erased-assertions-and-lemma-calls).
Choose a new work directory outside `crates` and `std`. Omit `--proof`
to compile every prerequisite from source. To reuse earlier results,
pass a checked byte and call tree or a complete package tree. The
launcher compares parent sources and requires their compiled objects.
The reused objects and compiler are trusted inputs. Set `S1_PACKAGE`,
`S1_CALLS` and `S1_ERASED` to use prebuilt helpers.

The driver orders 448 proof targets under six roots and extracts the
printers. It builds 23 fixture packages alongside prost and amount and
makes 14 invalid programs and eight changed programs from compiler
output. Each edit uses an existing JSON path. A missing operand or an
unexpected shape stops the check. The launcher compares the Lean and
Core inputs before and after their respective replays.

The [comparison](src/observations.mkt) consumes the Rust printer's
ordered rows and checks each Lean probe separately. The 630 goals,
57 function headers and all 22 summary lines from 21 probes must match.
Inspect `logs/production`, the individual `logs/DataErased*Probe` files
and `logs/results` in the work directory for the observations.

Add `--releases` and set `KAMOTSU` to the compiler driver paired with
`--compiler`. Both executables must stay fixed throughout the run.
This verifies eleven local unreviewed releases, then compares the locks,
artifacts, Ofudas and evidence on a second locked build. Lean and elan
are excluded from the release path. The [receipt reader](src/receipts.mkt)
checks the Core identity, assumptions, proof status, axioms and evidence
digests. It numbers the declarations in Core order and each declaration's
proofs in Ofuda order. Two independent Lean probes replay 89 receipts
and seven instantiated laws. See `logs/receipts` for their controls.
The rehearsals carry no specification approval.
