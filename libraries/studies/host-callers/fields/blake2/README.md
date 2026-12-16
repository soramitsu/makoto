# BLAKE2 digest and streaming proofs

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
module. All thirteen public functions have paired examples. The patch
keeps the ten upstream tests and their 27 assertions. Inside the tests it
adds only three counter invariants.

The digest specification follows a message from its little-endian words
through 96 BLAKE2b or 80 BLAKE2s mixing steps per block. It accounts for
the byte counter, final block flag and feed-forward. A full last block
is still final. An empty input uses one zero block with a zero count.
BLAKE2b includes the requested width in the initial state before
truncating the serialized output. The prefix operation reads only the
selected bytes.

A range that fits the available space in an empty or partially filled
block has an exact state contract at both output widths. Starting with
an empty block packs the new bytes and leaves zero padding. Appending
to a partial block ORs the byte into its little-endian lane and preserves
the rest of the pending words. An empty update preserves the entire
state in these cases. The contract specifies the operation even if a
caller supplied nonzero bytes beyond the initialized prefix.

A longer update completes a partial block before entering the block
loop. The loop maintains the consumed prefix length and capacity.

```text
start ≤ at ≤ end
s.bytes = old(s).bytes + (at − start)
s.bytes + (end − at) ≤ u64::MAX
```

These facts protect the byte counter even at exact capacity. Invalid
ranges and excessive counts preserve the whole state.

Coverage goes from 462/489 upstream to 872/877 in the trial. Twenty
original assertions now replay, including the personalized 512-bit
digest after an out-of-range update and two successful updates. The
two upstream counter increments moved when the partial fill became a
helper. Both had already replayed in the preceding 799/805 trial.
Compared with that trial the new inventory retains all six open IDs,
closes one, adds 107 proved IDs and retires 35 proved IDs. All ten
original tests remain. No previously proved ID reopened.

The five remaining assertions compare streams across forks, block
joins, personalization and split updates. For updates spanning multiple
blocks the contract checks acceptance and byte count. Equivalence with
successive byte pushes remains open.

Ten false edits target capacity, byte placement, the pending offset,
a digest input, block increments, feed-forward, the high counter word,
personalization, the final block flag and output writes. The controls
check the exact open IDs and K0201 diagnostics.

## Isolated runtime comparison

The [runtime probe](runtime.py) runs all ten original test bodies with
their 27 assertions converted to Boolean checks. It counts visits to each
site and checks all 946 evaluations, including 385 single-byte appends
and 11 splits across range updates. A wrong result exits with the index
of the failing test. A separate edit fills one byte too few when
crossing a partial block. This preserves the byte count, so the
comparison must catch it in the range-update test.

A separate 0.2 comparison library keeps the thirteen public functions,
their contracts and all 26 examples. It adds three output-buffer
adapters for the fixed-array results and six [examples](paired.mkt.in).
Each adapter must copy the entire specified digest on success and
leave a wrong-sized destination unchanged. The library retains six
upstream tests whose assertions all replay. The other four tests stay in
the linked inventory and in the separate runtime probe.

The comparison library replays 906 obligations. The 32 examples and
six tests pass in the interpreter, checked native code, ASan and TSan.
The unreviewed release verifies with no assumptions or capabilities.
A cold locked rebuild reproduces 909 files including the lock.

The [independent comparison](compare.py) checks generated C against
Python `hashlib` in 17,344 cases. These include all 15 literal expected
digests from the original source, BLAKE2b widths 1 through 64, prefixes,
both stream widths, personalizations, forked states and BLAKE2s-256.
At both stream widths the comparison flips each of the 128 personalization
bits separately, checks the initial state and compares the empty digest.
It checks pending block bytes and padding at 12,816 stream snapshots,
including exact block multiples. It also checks 4,140 joins against byte
pushes, 96 rejected ranges, 16 exact-capacity cases and 444 rejected
output calls. The counters near
`u64::MAX` are synthetic and test admission and rollback only.

Runtime comparisons do not establish the five open assertions or the full
linked release gate.
