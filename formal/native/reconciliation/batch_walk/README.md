# Linked batch candidates

Run `sh formal/native/reconciliation/batch_walk/test.sh` from the repository
root with a local Kamotsu, jq, xxd and shasum. Pass the absolute path to a
prebuilt `batch_walk` as the first argument to check that same executable.

Each command takes a raw little-endian instruction file. The `baseline`,
`carry` and `payment` commands return the entry and loop trees and a path
report as a JSON array. The `room`, `grouped` and `count` commands start at
the fast and slow loop heads. Prefix a command with `emit-` and supply the
corresponding trusted Lean template to emit one JSON header line followed
by the Lean module. The count variant also needs the JSON array of
instructions from [llvm_batch](../llvm_batch/src/main.mkt).

The fixtures are synthetic. Registers and spills have distinct locations.
The first three streams exercise a frame save, a descriptor read, an
early return, byte and word reads, a backedge, full writeback and register
restoration. Room and grouped exercise the two loop heads. Count covers
all 226 loop sites with four paths. Its operation list was read from
LLVM's disassembly of a local ARM64 image containing the fixture words.
The expected SHA-256 values cover the sorted JSON headers and exact module
bytes compared with the previous independent generators.

Only the [full audit](../README.md) checks a pinned image and independently
reduces its linked instruction words in Lean. These candidates supply
expressions for that reduction. Neither their construction nor a successful
synthetic test proves the behavior of the archived executable.
