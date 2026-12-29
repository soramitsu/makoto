# Bounded caller, allocation and retry checks

From the repository root, set `v` to a retained boundary observation.

```sh
audit=formal/native/reconciliation
run="$v/projection/seeded/capture/stack/caller/arm/validation/delta-run"
bash "$audit/boundary_image.sh" --image "$v/observed/project" --run "$run"
bash "$audit/boundary_image.sh" --image "$v/observed/project" --controls
sh "$audit/bounded_words/test.sh"
```

The launcher reads both executables as data. It builds local Makoto
packages in a private directory. To supply verified tools directly,
set `MAKOTO_IMAGE_READER`, `BOUNDARY_BINDINGS`, `BOUNDED_WORDS` and
`TIMED_CLOSURE` to absolute executable paths.

The [image reader](../../image/) extracts the named functions from a
single byte snapshot. The adapter may differ from its measured version
only at the call to the kernel. The [frame checker](../timed_closure/src/frames.mkt)
requires the same pinned kernel with a 144-byte frame. The
[import reader](../boundary_bindings/src/layout.mkt) rechecks all five
dynamic links against the original sections, binding table and unslid
helper targets. The [instruction checks](src/pattern.mkt) use
`std::arm64_encoding` to assemble expected loads, stores, addresses and
branches from their operands. The [report](src/linked.mkt) supplies
the original bodies for Lean, all fourteen section hashes and the
caller, retry and storage observations.

The standalone fixture uses `jq`, `xxd` and the
[sparse relink model](../boundary_bindings/fixtures/linked.hex).
It exercises 9,280 caller, 17,056 storage and 20,928 retry bit edits.
The [retry fixture](fixtures/retry.hex) contains 654 instructions from
the eight checked ranges assembled by the former independent reader.
The other 266 instructions are NOPs. The fragment check accepts the
modeled ranges and the full reader rejects the fixture's digest.

These checks match code and layout. They assume the oracle result at
the retry cut and the modeled Rust ABI and allocator contracts. Use the
original archive for the complete digest and proof replay.
