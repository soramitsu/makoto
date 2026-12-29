# Linked returns

Run the stages from the repository root. The same stages run in the release
composition, library progress and slot-memory checks.

```sh
formal/native/release/return_sites.sh probes IMAGE GUARDS_JSON OUT
formal/native/release/return_sites.sh pairs IMAGE OUT
formal/native/release/return_sites.sh stores IMAGE OUT
formal/native/release/return_sites.sh links IMAGE OUT
formal/native/release/return_sites.sh frames IMAGE LINK_REGISTER_DIR OUT
formal/native/release/return_sites.sh physical IMAGE REGISTERS PAIRS FRAMES GUARDS OUT
formal/native/release/return_sites.sh loans SLOTS_DIR PROGRESS_DIR GUARDS_DIR
formal/native/release/return_sites/test.sh [SIGNED_IMAGE]
formal/native/release/return_replay/test.sh
```

The [Makoto generator](src/main.mkt) reads raw instruction bytes from the
image using the function addresses, stack depths and import resolution from
the existing Mach-O and Flow checkers. It binds Darwin probes to the guard
prologue, identifies paired X30 spills and reloads, checks each routine's
machine digest, and resolves direct calls and tail branches. It emits the
Lean statements, changed-instruction controls, register and store checks,
and the bindings between call footprints and the certified physical frames.

The standalone `stores` stage requires Apple's `xcrun llvm-objdump`. It
disassembles a copy of the received image. The [operand parser](src/operands.mkt)
interprets the LLVM text independently of the Lean decoder. The
[image check](src/stores.mkt) requires one observation per linked address
and one interpretation per encoding. It orders the words numerically and
emits batches of 128 decoding checks. Five separate controls observe the
effects of a changed index scale or extension, pair addressing mode,
second value or post-increment. The stage writes `store-check.json` after
replaying both modules. The full return proof embeds the same result under
`store_operands`.

On the image with SHA-256
`2b1150f4de4057b829f617219b8e24a08ff7dfcab16d70d21ad49e19c3a84e89`,
LLVM reported 11,288 linked instructions and 5,430 distinct encodings.
The 1,614 store instructions included 707 pairs.

The [link-register and frame-pointer generator](../link_marks/) supplies
the `links` stage and the direct stack-word checks. Pass the output of
`links` as `LINK_REGISTER_DIR` to `frames`.

The [Makoto controller](../return_replay/) checks the prerequisites and
assembles the reports. The [stage runner](../return_sites.sh) invokes the
checkers, runs Lean and leanchecker on the modules, and publishes the
report after all modules pass. Generating a module alone does not qualify
the linked image. The normal-execution, stack and ABI assumptions remain
in the reports and
[physical return model](../physical_returns.lean.inc).

The standalone test covers synthetic instruction pairs, positive and
negative branch displacements, changed destinations, receipt mismatches,
register batches, the 156-entry writeback proof and a controlled loan
fixture. It also checks all seven store opcodes, a repeated encoding,
missing and ambiguous observations, and malformed operands.
Passing the signed image with SHA-256
`7d46fe7a4e7144d98399eb103f6a0c0c2c9e2b92cea69ee861d52e2e8c00848d`
also checks both Darwin probes against the archived source digest and
rejects changed guard evidence. To exercise the full kernel replay, run
the corresponding stage with its original image and dependency directory.
