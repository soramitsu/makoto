# Integer target requests and observer

Run `sh formal/native/reconciliation/scalar_samples/test.sh` with jq,
shasum and Kamotsu built from this checkout. The optional first argument
selects a frozen binary. The test checks 2,112 input records, the complete
C source and the first and last post-state mismatches against reference
results from the earlier generator.

The [scalar audit](../concrete_scalar.md) passes the ordered target list as
an array of pairs. Each pair contains a generated function name and the
parameter table used by the [Lean renderer](../scalar_rows/README.md). A
parameter records the Sail and C names, Sail type and C carrier. The list
has at most 256 targets and each accepts at most nine arguments.

- `inputs TARGETS` emits 192 records per target. Each record has 44
  little-endian 64-bit words. It begins with the ordinal, PC, SP, flags
  and 31 general registers, followed by nine argument slots padded with
  zeros. The sampler derives each draw from the function name, one-byte
  trial index and draw label. Boundary values, aliases and register 31
  have explicit schedules.
- `driver TARGETS driver.c.in enums.json ABI MODEL` generates the observer
  using the reset ABI recovered from the same model. Every required
  register declaration, enum and prototype must occur as a complete
  interior line of the model. AArch32 targets must precede AArch64
  targets. The observer rejects exceptions, unexpected PSTATE changes,
  branches and sampling during a call.
- `difference TARGETS EXPECTED ACTUAL` compares 34-word records. A match
  emits `[]`. Otherwise the result names the first mismatching target,
  its trial index and all differing word indices and hexadecimal values
  in that record. A wrong byte length fails without emitting a result.

The synthetic declarations and ABI are text fixtures. They do not link
an emulator. A separate comparison used 198 signatures from paired Sail
and generated C fixtures, including 159 AArch32 targets. The generator
matched 13,381,632 request bytes and 40,619 observer bytes. The programs
for that output comparison were identities. The historical 127-target
qualification needs the inputs listed in the scalar audit.
