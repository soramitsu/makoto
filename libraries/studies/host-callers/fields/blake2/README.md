# BLAKE2 byte counters and digest comparisons

From the workspace root, use Python 3.11 or newer, a C11 compiler and the
[upstream revision](../../../../sources.toml) in `libraries/blake2`.

```sh
cargo build --release --locked --offline -p kamotsu -p makotoc
python3 -B libraries/studies/host-callers/fields/check.py --package blake2 --controls --sanitize
```

Pass `--kamotsu PATH --makotoc PATH` for a separate target directory.
Omit `--sanitize` outside Apple ARM64. The [runner](../check.py) checks both
the upstream tree and the [trial patch](../../sources.toml) in temporary
exports. Lean and elan are hidden and the evidence cache is disabled.

## Linked proofs

The 0.2 consumer uses the time capability and depends on the original 0.1
module. The patch adds six loop invariants in `update`, three in test
loops and stronger byte-count and rollback contracts. All executable lines,
ten tests and original assertions are retained. Both loops maintain

```text
start ≤ at ≤ end
s.bytes = old(s).bytes + (at − start)
s.bytes + (end − at) ≤ u64::MAX
```

Together these facts show why completing the pending block and adding a
fresh block both fit in the counter, even at exact capacity. An invalid
range or an excessive count leaves the complete state unchanged.

The ten public operations with byte-count, range or rollback contracts
now have 20 examples on their original signatures. These include the
initialized words of empty streams and the little-endian pending block
for `abc`. Each example checks what its contract admits or excludes.
The interpreter tests the concrete outcome separately.

Coverage goes from 462/489 to 542/562. Every old ID and class survives.
All 73 added goals replay, including the refinement of the empty stream
used in client examples. Seven previously open IDs now replay. They
cover both counter increments and five test assertions. The 20
remaining assertions compare digest bytes. The three controls reject
an off-by-one capacity check, a double increment and adding the end
position in place of the block length. Each control checks the exact
open IDs and K0201 diagnostics.

## Isolated runtime comparison

The [runtime probe](runtime.py) runs all ten original test bodies with
their 27 assertions converted to Boolean checks. It counts visits to each
site and checks all 946 evaluations, including 385 single-byte appends
and 11 splits across range updates. A wrong result exits with the index
of the failing test.

The three functions returning fixed arrays have no postconditions
characterizing the digest. A separate 0.2 comparison library keeps every
production body and uses those three functions privately. Public
output-buffer adapters enforce the exact digest width and preserve a
wrong-sized destination. Six [adapter examples](paired.mkt.in)
join the original 20 to cover all 13 entry points. The ten upstream test
functions remain in the linked proof inventory above.

The comparison library replays 533 obligations. All 26 examples pass in
the interpreter, checked native code, ASan and TSan. The unreviewed
release verifies with no assumptions or capabilities. A cold locked
rebuild reproduces 536 files including the lock.

The [independent comparison](compare.py) checks generated C against
Python `hashlib` in 17,088 cases. These include all 15 literal expected
digests from the original source, BLAKE2b widths 1 through 64, prefixes,
both stream widths, personalizations, forked states and BLAKE2s-256.
It also checks 4,140 joins against byte pushes, 96 rejected ranges, 16
exact-capacity cases and 444 rejected output calls. The counters near
`u64::MAX` are synthetic and test admission and rollback only.

Runtime comparisons do not establish the 20 open assertions or the full
linked release gate.
