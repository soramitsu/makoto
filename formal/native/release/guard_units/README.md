# Closed Unit guard fixtures

The [entry observer](../guard_entries/README.md) selects closed Core
fixtures and provides ordered function bodies. The independent
[Core evaluator](../../package_closed.py) records stack cells, fetches and
call arguments. Makoto changes the X8 result pointer and checks the
location returned by a second execution. The [reader](src/main.mkt)
regenerates the per-routine evidence and Lean source for all eight
Unit fixtures. The report binds the compiled source and image and
states the frame, callee and ABI assumptions.

For the six closed SHA and schema fixtures, the [entry observer](../guard_entries/README.md)
runs the independent
[register interpreter](../../sha_wrappers/src/machine.mkt). It observes the base,
index and actual writes of each reached store and records the writable
arguments at calls. The [Makoto generator](src/closed.mkt) checks those
observations against the linked instruction inventory, identifies
unreached stores and calls, and generates the Lean range proofs. It
also proposes a shifted SHA-224 result. The interpreter must observe
that the altered result crosses the saved guard.

For closed frame fixtures, the independent [caller interpreter](../../frame_closed/README.md)
checks the ABI, the Unit return and the saved guard. Makoto checks each
observed write against the instruction, including both operands of
paired stores and the complete writable loan at every call. It checks
the reached guard branch and excludes the failure exit. The archived
streaming image has six guarded frame fixtures, 214 ranges and 34
calls. The interpreter also checks the altered Header result pointer
proposed by Makoto. Lean checks that the original result misses the
guard and that the changed one overlaps it.

With a Kamotsu built from this checkout and Lean on PATH, run

```sh
UNIT_GUARD_CHECK_LEAN=1 sh formal/native/release/guard_units/test.sh
```

The frozen inputs cover 122 stores, 31 calls and 24 writable loans.
The fixture compares the original outputs and exercises 738 single-word
edits. The SHA-224 fixture checks three stores, one indirect result
and eight refusals. The malformed-frame fixture checks 103 ranges,
18 calls and eleven refusals. The Lean test also checks both altered
results and the rejection of a false path claim.
To regenerate from a matching historical image and Core pair, run

```sh
sh formal/native/release/guard_package.sh --mode units "$image" "$core" "$work/units"
sh formal/native/release/failure_flow.sh --mode sha-fixtures "$image" "$core" "$work/sha-fixtures"
sh formal/native/release/failure_flow.sh --mode frame "$image" "$core" "$work/frame"
```

Use empty output directories for fresh runs. The commands cover the
Unit, SHA and frame fixture groups. The complete normal-branch replay uses all eight
groups and the reload proofs.
