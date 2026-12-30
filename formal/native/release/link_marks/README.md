# Return addresses and saved stack bytes

Use a local Kamotsu built from the checkout and the Lean toolchain pinned
under `formal/lean`. Run the stages with a fresh work directory. `IMAGE` and
`CORE` must come from the same linked library.

```sh
release=formal/native/release
sh "$release/return_sites.sh" links "$IMAGE" "$work/links"
sh "$release/link_slot_memory.sh" "$IMAGE" "$work/direct"
sh "$release/link_slot_memory.sh" "$IMAGE" "$work/arguments" \
    --arguments "$CORE" "$work/direct"
sh "$release/link_slot_memory.sh" "$IMAGE" "$work/aliases" \
    --aliases "$work/direct" "$work/arguments"
sh "$release/link_slot_memory.sh" "$IMAGE" "$work/calls" \
    --calls "$CORE" "$work/direct" "$work/arguments"
sh "$release/link_slot_memory_package.sh" --compressors-only \
    "$IMAGE" "$CORE" "$work/direct" "$work/compressors"
sh "$release/crc64_memory.sh" --copy-only "$IMAGE" "$work/direct" "$work/copy"
sh "$release/slot_stack/test.sh"
LINK_MARKS_CHECK_LEAN=1 sh "$release/link_marks/test.sh"
```

The [stack reader](../slot_stack/README.md) and linked return driver
collect the checked Mach-O addresses, imports, probes and Flow stack
depths. [The generator](src/main.mkt) reads instruction words from
the image itself. It checks that the function table is contiguous and the
depth array covers every instruction. The hosts replay the resulting
modules with Lean and leanchecker before writing any proof receipt.

## What each stage establishes

* `links` uses [a forward analysis](src/marks.mkt) to track the incoming
  X30 and its saved stack copy. At a branch join it keeps the facts common
  to every path. The [link-register model](../link_register.lean.inc)
  checks the proposed labels. The result assumes ordinary ABI calls and
  a private saved slot while the return address is live.
* The direct stage uses a separate frame-pointer proposal and groups at
  most 48 instruction rows in a local check. The [stack-word
  model](../link_slot_memory.lean.inc) verifies the actual write shape
  and whether it can overlap the saved bytes. The aggregate uses each
  checked batch theorem once. A single batch supplies its theorem directly.
* The [compressor pass](src/compressor.mkt) tracks the stack pointer,
  hash-state pointers, integer offsets and the two loop counters. It
  proposes a checkpoint every 36 steps. The [independent decoder](../link_slot_memory_sha.lean.inc)
  checks every linked word and Lean checks every segment, including the
  repeated rounds. A second trace redirects the first state store to
  the message pointer. Lean verifies rejection and checks that the
  altered instruction changes the destination byte.
* The argument stage uses the Core type layouts to place arguments in
  registers. It tracks a single origin and offset for each address. At a
  join the incoming values must agree. [The argument
  model](../link_slot_memory_arguments.lean.inc) checks the claimed byte
  bounds. [The physical store model](../slot_argument_store.lean.inc)
  then checks what the instruction writes.
* The [finite-alias pass](src/aliases.mkt) propagates
  stack offsets for the remaining stores. A conditional selection requires
  both alternatives. At a join the pass drops a register when more than
  four offsets are possible. Dropping a fact leaves its dependent stores
  unproved. The [alias model](../link_slot_memory_aliases.lean.inc)
  independently checks the retained facts and every selected footprint.
* The [call pass](src/calls.mkt) follows each fixed argument back to a
  stack address or an incoming argument. A branch join preserves an origin
  only when every incoming value agrees. The [call
  model](../link_slot_memory_calls.lean.inc) checks each proposed extent.
  The [joint check](../slot_call_joint.lean.inc) uses the receipt and the
  full ABI table to check all arguments at each call together. The host
  checks the imported source hashes and rejects any uncovered argument.

On the image with SHA-256
`2b1150f4de4057b829f617219b8e24a08ff7dfcab16d70d21ad49e19c3a84e89`,
the 156 routines contained 11,288 instructions. The 25 return-address
batches checked 274 returns, six tail transfers, 83 saves and 139 reloads.
The 19 stack batches classified 83 saves, 805 other direct stack stores
and 726 indirect stores. The argument stage covered 417 indirect stores
in 65 routines. Of these, 317 wrote through incoming arguments and 100
wrote to private stack bytes. The alias stage covered another 36 in
seven routines. Other store
families have their own checks in the full package proof.

The compressor proof checked all 2,945 SHA-256 steps and 4,801 SHA-512
steps. The two routines account for eleven indirect stores, five and
six respectively. The host checks all 32 proof batches and records the
per-module hashes in `link-slot-sha.json`.

The call proof covered 87 arguments at 81 calls. Of those arguments, 86
came from the local stack and one came from the caller. Six calls needed
two extents each. Lean confirmed all 12 single-register omissions would
fail completeness.

The standalone test needs no archived image. Omit `LINK_MARKS_CHECK_LEAN=1`
to check only generation and negative controls. It exercises lost links,
missing restorations, a changed call destination, unreachable words,
inconsistent layouts, register exhaustion, unknown argument layouts,
a shortened loan, a store selected between two possible bases and a call
extent overlapping the saved word by one byte. The compressor fixtures
check 218 checkpoints, both destination changes and eight refusals.
With Lean enabled the test decodes the linked words and compares the
complete generated sources and reports. The `--compressors-only` command
also compiles and independently replays all segment proofs.

## CRC64 copy stores

The [vector pass](src/crc_vector.mkt) recovers the copy loop's basic
blocks and propagates intervals for the remaining byte count. A join keeps
a temporary's offset only when every incoming path agrees. The generated
Lean proof checks each block against the raw instructions, including the
stores and the transition to the scalar tail with fewer than 16 bytes
remaining. The queue refuses proposals requiring more than 65,536 visits.

The independent [symbolic observer](../../crc64_machine/src/edges.mkt) checks that every
scalar write uses the source byte forms at the corresponding offset. The
[scalar pass](src/crc_edges.mkt) checks each reported instruction, decoded
address and width against the minimum length for that path. It covers
all 16 residues for the short, long and tail phases in both read and copy
modes. The host also checks that the vector and scalar proofs partition
all indirect stores. The saved-slot result assumes the writable copy
destination is nonwrapping and disjoint from the saved return address.

For linked image
`2b1150f4de4057b829f617219b8e24a08ff7dfcab16d70d21ad49e19c3a84e89`,
the [984 words](crc.hex) and [96 scalar observations](crc-paths.json)
produce 19 vector blocks and cover 38 vector and 14 scalar store sites.
The fixture checks the exact proof sources, block projections and store
paths. Its nine controls include a changed destination register, a
truncated vector phase and a store in checksum-only mode.
