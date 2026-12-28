# Closed Unit guard fixtures

The [host](../guard_package.py) feeds the closed Core observations and
ordered function bodies to the [Makoto reader](src/main.mkt). The
reader regenerates the per-routine evidence and Lean source for eight
Unit fixtures. The host compiles the source and records its identity
alongside the image identity. The claim retains the frame, callee and
ABI assumptions in the report.

With a Kamotsu built from this checkout and Lean on PATH, run

```sh
UNIT_GUARD_CHECK_LEAN=1 sh formal/native/release/guard_units/test.sh
```

The frozen inputs cover 122 stores, 31 calls and 24 writable loans.
The fixture compares the original outputs and exercises 738 single-word
edits. The Lean test also checks rejection of a false path claim.
To regenerate from a matching historical image and Core pair, run

```sh
python3 -B formal/native/release/guard_package.py --mode units "$image" "$core" "$out"
```

Use an empty output directory for a fresh run. The standalone check
covers the Unit group. The complete normal-branch replay uses all eight
groups and the reload proofs.
