# Linked ARM64 wide division

Run from the repository root with Kamotsu built from this checkout, Apple
Clang and the pinned Lean toolchain.

```sh
sh formal/native/wide_division_arm/check.sh --lean-bin "$LEAN_BIN" --mutations
sh formal/native/wide_division_arm/test.sh
```

The [host adapter](check.sh) invokes Clang with the benchmark flags, calls
the [Mach-O reader](../image/src/main.mkt) and runs Lean 4.30.0 and
`leanchecker` in a temporary tree. The [driver](src/main.mkt) checks the
benchmark fixture against the helper bodies that the
[C generator](../../../toolchain/cgen/fragments.c) writes. It verifies the
exported address, layout and linked instruction hashes before generating
any proof.

The [lifter](src/machine.mkt) follows all three wrapper paths and five
quotient paths in each image. Each decision sequence has to reach the
specified exit with exactly its branch bits consumed. Together they cover
both continuations at each branch and all 202 unsigned and 218 signed
instruction words. For the signed helper two extra equations establish the
magnitude and sign blocks. Both the individual equations and their dispatch
tables are checked against the [Lean model](../../lean/audit/WideDivisionArm.lean).
The three modules have 21, 10 and 24 dependency reports. The optional
controls bypass the instruction hashes, require five specific structural
refusals per image and check that Lean rejects two changed operands and a
reversed decision per image.

The portable test uses [retained code and layout observations](fixtures)
from the linked helpers. It compares the generated source with the
previous driver's SHA-256 digests and exercises the report reader with
synthetic logs. Run the Darwin command for linked image and kernel checks.

The reader, decoder, transfer semantics and ABI remain trusted. This audit
assumes ordinary execution with valid, distinct objects for the result
pair and the 64-byte frame. Caller guards, inlined or differently compiled
helpers, asynchronous faults and execution time remain outside its scope.
