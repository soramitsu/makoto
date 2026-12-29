# MOPS trial generator and reference interpreter

Run the fixture with Kamotsu built from this checkout, jq and shasum.

```sh
sh formal/native/reconciliation/mops_trials/test.sh
```

The optional first argument selects a frozen executable. The fixture
uses the 40 selectors extracted from the Sail load/store clauses and
480 expected opcode paths. The complete [memory audit](../integrated-memory.md)
reconstructs these from the pinned Sail and C readers on every run.

## Commands

- `opcodes SELECTORS` enumerates each instruction kind and option at
  all three stages and four size fields, with zero register fields.
  Each selector row consists of the kind index, option and SEE tag.
  The kind order is CPY, CPYF, SET and SETG.
- `generate SELECTORS WORDS` checks each opcode and tag sequence, then
  runs the common and policy-only suites. A SET or SETG instruction
  first reaches a copy selector. Only a valid size can reach the
  second tag. Changed or incomplete tables fail without emitting data.
- `moves PAIRS` encodes up to 65,536 register/value pairs with
  `std::arm64_encoding::move_immediate`. Each result is a list of
  MOVZ and MOVK words. The [float trials](../integrated-float-trials.md)
  use this interface to initialize every binary16 input in one batch.
- `difference EXPECTED ACTUAL` returns an empty array for equal streams.
  For unequal streams it gives the first differing byte position and
  the next 16 bytes of each stream in hexadecimal, stopping at EOF.

## Expected observations

The generator emits three little-endian 64-bit byte lengths, then
`inputs.bin`, `states.bin`, `events.bin` and a single JSON object.
That object holds the per-suite counts, deduplicated Lean setup
observations and trial records. Each record includes the byte offsets
and lengths for all three streams. The interpreter decodes each
initializer and checks the resulting registers before the first MOPS
step. It tracks the two observed RAM windows, preserves the tag sentinels
and records partial progress on a memory fault.

The original interpreter and this implementation agreed on 1,208,576
request bytes, 12,625,600 state bytes, 3,519,744 event bytes, 3,648
trial records and 264 distinct setup results. Reversing the selector
order and assigning fresh tags also gave identical observations
between the two implementations. The standalone test checks generated
expectations. Running the two combined Arm objects still requires the
packets and builds listed in the memory audit.
