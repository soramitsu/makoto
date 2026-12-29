# Array and field paths

Run `sh formal/native/checked_buffers/test.sh` with a checkout build of
Kamotsu, jq and shasum. Optionally pass an existing executable.

* `bind-array` and `bind-fields` check the result of
  `core_tables select CORE PLAN` for the local array and field plans.
* `write_paths` and `read_paths` match the checked-image instructions and
  reconstruct byte locations from the loop and shift operands at strides
  9, 2 and 1. The optimized [array paths](../release/array_plans/) have
  their own instruction and lane decoder.
* `reserve`, `begin` and `patch` check the nested-field reservation,
  writer update and backpatch. The patch proof requires the same prefix
  writer at both calls and a linked memmove for overlapping copies.
* `arrays`, `fields` and `fields-release` emit the candidate Lean modules
  from the observed paths and [wrapper states](../checked_calls/).
* `metadata` and `prepare` supply the [mutation driver](../span_calls.sh)
  with retained entry ranges and the inputs for each original or changed
  body. All instruction bytes come from the current image. Both replays
  use the original target addresses.

The [block fixture](fixtures/blocks.json) reconstructs the matched words
with inert filler in unobserved slots. Low-bit edits in all 453 slots
reproduced the reference checker’s 357 rejections and 96 unchanged
observations. These are block-level controls. The checked fixture image
has different array and backpatch loops. The signed 2b1150 image
reproduced the array Lean source and object. The older 7d46 image still
stops at offset 0x38 in the independent release decoder.
