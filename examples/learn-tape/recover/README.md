# Recovering the start of a writable tape from emissions

This native Makoto library takes a dense transition table, a contiguous
sequence of emitted bytes and a tape width. It infers the initial control,
an interval of possible head positions and constraints on the initial tape.
**There is no list of candidate starts.** A single relative description
can represent exponentially many tapes. The table may be known in advance
or trained with [`tape::learn`](../README.md).

## Worked example

In [`example_run`](src/recover.mkt) two controls toggle the current bit
and pass control back and forth. Another control reuses emission 20.

| Control | Read | Write | Move | Next | Emit |
| ---: | ---: | ---: | --- | ---: | ---: |
| 0 | 0 | 1 | Right | 1 | 10 |
| 0 | 1 | 0 | Right | 1 | 11 |
| 1 | 0 | 1 | Left | 0 | 20 |
| 1 | 1 | 0 | Left | 0 | 21 |
| 2 | 0 | 0 | Stay | 2 | 20 |
| 2 | 1 | 1 | Stay | 2 | 30 |

Suppose a two-cell run emits `[21, 10, 20, 11]`. Only control 1 reading
a one can start it. The first action moves left, so the head must start
at position 1. The second action reads a zero at position 0 and enters
control 1. That resolves the otherwise ambiguous byte 20. Its zero
comes from the first action's write. The recovered initial tape is
`[0, 1]`. The example starts the parent runner from this result and checks
the observed four bytes and the next two emissions, 21 and 10.

Now take `[10, 20, 11, 21]` with width three. Either head position 0
or 1 is possible. The initial tapes have the forms `[0, 0, ?]` and
`[?, 0, 0]`. The middle byte is certainly zero. The two ends remain
unresolved. The `movable` example also tests `[10, 21, 11, 20]`, for
which the two positions give conflicting information about that middle
byte.

## Calling the library

For a known `m` from the table above, this fragment uses caller-owned
scratch space. The initial contents of the buffers carry no information.

```makoto
let bytes = [21u8, 10, 20, 11];
let empty = tape::Sample { state: 0, read: 0, rule: m[0] };
let mut trace = [empty; 4];
let mut slots = [recover::Slot { initial: 0, last: 0 }; 3];
let r = recover::learn(&m, 2, &bytes, 2, true, &mut trace, &mut slots);
if r.code != 0 { return false; }
let a = recover::query(2, r, &slots, 0);
let b = recover::query(2, r, &slots, 1);
r.control == 1 && r.low == 1 && r.high == 1 && a == 0 && b == 1
```

- `learn` takes the table, alphabet size K, emissions, width W, a
  lookup flag, one `tape::Sample` per emission and at least 2W − 1 slots.
  Use K between 1 and 256 and a positive W. No heap allocation is needed.
- `decode` alone converts the raw bytes to actions. It validates the
  complete table, searches all rows for the first byte, then uses the
  previous next-control to limit the allowed rows. With the flag set
  to true it scans only that block of K rows on subsequent steps. With
  false it scans the whole table and filters by the same interval.
- `reconstruct` alone accepts an observed action trace of `tape::Sample`
  records. It checks the control chain, directions, tape consistency
  and workspace bounds. It assumes the supplied actions are authoritative.
  Use `learn` for the additional table and emission checks.
- On success `r.low..=r.high` denotes all possible zero-based start
  positions, inclusive. To inspect a relative cell d use slot W − 1 + d.
  It contains the first byte read and the latest byte written, in
  `initial` and `last` respectively. Both use 256 for an untouched cell.
  At a chosen start p the absolute cell j uses displacement j − p.
  Fill unconstrained initial cells with any legal alphabet symbol.
- `query` reports an initial byte at an absolute cell only if every
  position gives the same observed constraint. It returns 256 for an
  unobserved or disputed byte and 257 for invalid arguments. It has no
  alphabet argument, so an unread cell stays unobserved even with a
  one-symbol alphabet. Keep the returned family, width and slots together.

| Code | Meaning |
| ---: | --- |
| 0 | Success. Read `control`, `low`, `high` and the slot constraints. |
| 1 | Invalid input, missing transition, invalid trace or insufficient buffers. |
| 2 | More than one allowed row emits this byte. Recovery stops here. |
| 3 | A read conflicts with an earlier write or the head excursion cannot fit. |

Discard the outputs on a nonzero code. A collision is local. Even if
later evidence could disambiguate it, the decoder does no backtracking.
The `blocked` example starts with byte 20 and demonstrates this case.
For gaps or corruption in the emission log, the
[finite-bank learner](../latent/README.md) supports sparse noisy labels
if alternatives can be supplied explicitly.

## What the proofs cover

The [contracts](src/recover.spec.mkt) certify that every decoded row has
the measured emission, is the unique emitting row in the allowed range,
and has the decoded control and read byte as its quotient and remainder
by K. The first range is the entire table. A later range is the block
selected by the preceding action. The [proofs](src/recover.proof.mkt)
also establish the following facts.

- `exact` proves both directions of the characterization for a recovered
  trace. For any concrete initial tape of the given width, control and
  position, `accepts` on the compact family is equivalent to `compatible`
  on the concrete start. The latter checks the initial control, every
  head position through the final move and every read against the
  concrete tape or the latest earlier write at that address.
- `projection` proves that any definite answer from `query` agrees with
  every compatible concrete start. `choice` states uniqueness for any
  rival emitting row within the same search interval.
- The proof keeps first reads separate from later writes. It uses
  translation of relative addresses to characterize every admissible
  position. A move at the final tick still constrains the possible starts,
  including an action that enters the halted state.

The set equality is conditional on the decoded trace. It applies to a
finite contiguous run on a finite workspace. It establishes no truth
claim about a learned transition table beyond its checked contract.
The library need not identify a single start to return useful evidence.

For T bytes and R transition rows, table validation and scoped search
take O(R + TK) time. Full search takes O(TR). Reconstruction takes
O(T + S) time for S supplied slots, and a query scans at most W possible
starts. The trace and slots are the only variable-size buffers.

## Native benchmark

The [driver](bench/src/main.mkt) uses four-symbol tables and rotates
through four hidden controls and widths two through five. Its generated
inputs follow two toggling cells with the independently specified read
cycle `0, 1, 1, 0`. A few controls have recognizable starting emissions.
Most emissions recur across different controls. Every timed call checks
the inferred control, position interval, encountered initial symbols and
decoded emissions. Weighted checksums cover the actions and relative
slots. The driver normalizes for differing numbers of calls.

Each row aggregates 96 alternating-order pairs across six macOS arm64
runs with a 512 KiB stack limit. All 384 checksum comparisons matched.
Wall times are median microseconds per recovery, including table validation.
Speedup is the median of the paired ratios of per-call times. The
difference between a ratio of medians and the median ratio can be
substantial on this busy machine.

| Controls | Bytes | Full scan µs | Scoped search µs | Speedup | Scoped wins |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 64 | 1 | 0.53 | 0.55 | 1.00× | 38 |
| 8 | 128 | 21.61 | 2.08 | 6.18× | 86 |
| 64 | 128 | 41.99 | 3.91 | 14.78× | 96 |
| 256 | 128 | 183.59 | 5.62 | 32.00× | 96 |

The one-byte case ties 14 times and has no consistent gain. Only later
bytes can exploit the known control. For 256 controls, recovering 128
bytes visits 1,024 + 127 × 4 rows in scoped emission search, compared
with 128 × 1,024 in a full scan. Both paths separately validate the table.

## Reproduce with Makoto 0.2

Run from the repository root with the Makoto tools on the path. The
temporary directory keeps generated locks and evidence out of the source.

```sh
set -e
export KAMOTSU_EVIDENCE_CACHE=off
out="$(mktemp -d)"
src=examples/learn-tape
p="$out/recover"
b="$p/bench"
mkdir -p "$b"
cp -R "$src/Kamotsu.toml" "$src/src" "$out/"
cp -R "$src/recover/Kamotsu.toml" "$src/recover/src" "$p/"
cp -R "$src/recover/bench/Kamotsu.toml" "$src/recover/bench/src" "$b/"
cp "$src/recover/bench/Kotowari.toml" "$b/"
kamotsu --package "$p" fmt --check
kamotsu --package "$b" fmt --check
kamotsu --package "$p" check
kamotsu --package "$p" proof-coverage --report "$out/goals.json"
kamotsu --package "$p" test --native --sanitize --coverage-report "$out/tests.info"
kamotsu --package "$b" test --native --sanitize --coverage-report "$out/bench.info"
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/recoverbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
shasum -a 256 -c "$out/first.sha256"
for trial in 1 2 3 4 5 6
do
    (ulimit -s 512 && "$bin") > "$out/timings.$trial"
done
wc -l "$out"/timings.*
```

The local library check replayed 1,023 of 1,023 proof obligations.
Its 44 examples include 26 from the parent. The benchmark adds four
clock-free examples. Both suites agreed across the interpreter, native
execution, AddressSanitizer and ThreadSanitizer. Coverage reached
225 of 233 library lines and 64 of 126 benchmark lines. The portable
tests exercise both search modes on short traces. The release binary
runs the timed batches separately.

A disposable copy with six mutations produced `K0201` failures at all
six sites. They reversed the emission check, skipped storing a decoded
action, accepted a stale read, stored a write as the original byte,
dropped a head-position bound and inverted the consensus test.

Independent verification replayed 1,155 of 1,155 release obligations
without cache or search. The locked rebuild reproduced both files byte
for byte. This local unreviewed stage S0 run uses the trusted native
backend. SHA-256 file digests follow.

```text
2265e75e52b92be618db50d15a354759f22e1284e3ca4cd4294ac30f4498495b  recoverbench
1f6036c0a84cb4c150b71544e470c830f4cc0ca3c49d8c6e5cef381c80825aed  recoverbench.ofuda
```
