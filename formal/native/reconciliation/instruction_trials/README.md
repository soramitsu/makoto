# Single instructions on the Arm Sail machine

Run `sh formal/native/reconciliation/instruction_trials/test.sh` from
the repository root with a Kamotsu built from this checkout. The test
uses two short captures from the pinned Sail C machine. It checks the
input plans, every request byte and the reports, including register and
page comparisons. The ten-word sample covers a register-offset
load, stores, an atomic add with wraparound and indirect transfers. The
second sample uses all sixteen trials for BSL, B.NE and RET. Only B.NE
must reach exactly two distinct destinations. The fixtures include
malformed plans, truncated responses and changed observations.

The [grouped audit](../grouped-arm64.md#reproduction) connects the
driver to a running emulator. The Capstone and Z3 evaluator in
[vector_isa](../vector_isa.py) derives concrete effects before any
emulator replies are available. The host forwards each request to the
C adapter. The checker reads the emulator's stdout directly.

## Protocol

All integers in binary records are unsigned and little endian. Fixture
files ending in `.meta` and `.effects` use hex for these records. The
gzip files contain the original binary Sail replies in order.

1. `plan PROGRAM` takes a trial mode byte (0 for one trial per word,
   1 for all sixteen), a region count byte and the regions. Every
   region has a byte-length-prefixed name and a 32-bit word count.
   Each entry contains PC (8 bytes), code (4 bytes), five bytes for
   conditional, base, index, sole X9 input and access count, then a
   byte-length-prefixed mnemonic. The base and index use 255 for absent
   and the base uses 31 for SP. The plan emits PC, X0 through X30, SP,
   NZCV in the low nibble and Q0 through Q31. Each Q is 16 bytes, all
   other registers are 8. A 4,096-byte page follows each memory case.
2. `steps PROGRAM EFFECTS` regenerates the same plan. Each access has
   an 8-byte address, width and write flag (one byte each) and a
   zero-extended 16-byte value. A byte counts the changed registers,
   each represented by an ID and a 16-byte value. IDs follow X0 to
   X30, Q0 to Q31, SP, NZCV and PC. The checker validates loaded bytes
   and makes pure stores observable by changing input bytes that would
   otherwise stay the same. A prior load protects its bytes from this
   change. The checker sends one length-prefixed frame per trial. Only
   a complete replay emits the final zero length and JSON report.
3. The upper-lane control uses mode byte 2 for a single BSL trial.
   `probe PROGRAM EFFECTS` returns the predicted bank and code for
   corruption by the host. The regular `steps` command must reject
   the changed result.

The test assumes the independently decoded effects, including the
access list. Comparing final memory cannot establish read order, the
presence of redundant stores or atomicity. Trial inputs can include
unreachable states. Replay of the fixture does not establish that the
original timed images are available or unchanged.
