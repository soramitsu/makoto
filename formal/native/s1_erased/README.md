# Erased assertions and lemma calls

Run `sh formal/native/s1_erased/test.sh` for the transport and negative
fixtures. Use a Kamotsu built from this checkout. Pass an executable as
the first argument to test an existing build.

The [full replay](../../lean/audit/S1/data_erased.sh) needs the pinned
Lean, a matching makotoc, the Echo Core and an offline Cargo cache.
See the [reproduction command](../../../docs/native-proof-tasks.md#erased-assertions-and-lemma-calls).
Choose a new work directory outside `crates` and `std`. Omit `--proof`
to compile every prerequisite from source. To reuse earlier results,
pass a checked byte and call tree or a complete package tree. The
launcher compares parent sources and requires their compiled objects.
The reused objects and compiler are trusted inputs. Set `S1_PACKAGE`,
`S1_CALLS` and `S1_ERASED` to use prebuilt helpers.

The native driver orders the dependencies, extracts the printers and
builds 13 test packages alongside prost and amount. It creates 14
invalid programs and eight changed programs from the compiler output.
Each edit uses an existing JSON path. Missing operands or an unexpected
shape stop the check. The launcher checks for changed Lean and Core
inputs after the respective replays.

The [comparison](src/observations.mkt) consumes the Rust printer's
ordered rows and checks each Lean probe separately. All 510 rows must
agree and every summary must match. The first output line retains the
earlier 473-row subtotal for consumers of the existing report. Inspect
`logs/production`, the individual `logs/DataErased*Probe` files and
`logs/results` in the work directory for the underlying observations.
