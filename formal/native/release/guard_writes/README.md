# Constructor and streaming stack guards

The [entry observer](../guard_entries/README.md) collects every linked constructor
and the independent Core and machine results for each initializer tag.
Makoto compares the byte sequences, checks that their visited words cover
every normal instruction, and decodes stores between the canary save and
reload. Each store records its PC, base region, signed offset and width.

The [Lean model](../guard_indirect_init.lean.inc) decodes the complete
body independently. It checks the proposed windows and proves that a
trace of these writes preserves all eight canary bytes when the hidden
result is valid and disjoint from the private stack. The altered SHA-512
store must remain inside the frame and overlap the canary. The host runs
both Lean and leanchecker before writing `initial-guards.json`.

For `updates`, the host first replays the [compressor argument proofs](../sha_loans/README.md)
and the independent register and memory traces of compression and
streaming. Makoto checks that each compressor call lies between the
guard save and reload. It decodes the indexed byte store and all stores
through the context pointer in each update. The [Lean model](../guard_indirect_sha.lean.inc)
checks the complete instruction list and proves preservation of the
saved bytes. The controls change the index mask or the mutable state
address. Their proofs exhibit overlap with the guard. The full package
also regenerates each update module from the linked words and checks
that it matches the archived source byte for byte.

Run the small renderer fixture with a Kamotsu built from this checkout.
The replay commands need a linked library image, its matching Core file,
and the Lean toolchain pinned by `formal/lean`.

```sh
sh formal/native/release/guard_writes/test.sh
sh formal/native/release/failure_flow.sh --mode initial "$image" "$core" "$work/initial"
python3 -B formal/native/release/guard_package.py "$image" "$core" "$work/updates" --mode updates
```

The full guard package includes both families. The small constructor
fixture exercises two proposed writes, split path coverage, the altered
destination and twelve refusal cases. The streaming fixture checks
guarded calls, four context stores, two overlap proofs and eleven
refusals. Use the replay commands to compile the generated modules.
