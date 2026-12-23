# A binary common superstring inside a hidden-state log

[`splice`](src/splice.spec.mkt) encodes a list of nonempty binary
words and a length bound `k ≥ 1` as a [`wander`](../src/wander.spec.mkt)
decision instance. It asks whether **some** explanation has at most
`k + 1` states. For example, `01` and `10` share the text `010` at
`k = 3`. Length two would require a match across the end of the
text, which the construction excludes.

## Consequence for joint search

Shortest common superstring is NP-hard even on a binary alphabet
([Gallant, Maier and Storer](https://www.sciencedirect.com/science/article/pii/0022000080900045),
[summary in CPM 2023, section 7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol259-cpm2023/LIPIcs.CPM.2023.17/LIPIcs.CPM.2023.17.pdf#page=14)).
The decision version is also in NP. A text no longer than the
concatenation serves as a certificate, and checking each occurrence
takes polynomial time.
The two directions below give a polynomial reduction to deciding
whether a capped fit exists, even with just three emission values.
A polynomial-time algorithm that always decided that question for
arbitrary logs and state caps would imply P = NP. This is a
complexity argument about the growing family of instances. The
native proofs concern the mapping and the fit predicate.

[Wide windows](../free/README.md) have an exact polynomial construction.
[Layered search](../layer/README.md) accepts mixed windows and
returns an explicit undecided status in ambiguous cases.

## Representation

Each `Bit` has a zero or one `value` and a `head` flag. The first
bit of each word has `head = true`, including the first bit of the
input. This flat representation permits repeated words and single
bits. Let `L` be the total number of bits. `encode` takes an output
slice of exactly `k + 2 + L` rows.

| Row or group | Delay from previous row | Allowed emission |
| --- | --- | --- |
| 0 | 0 | 2 |
| 1 through k | 1 | [0, 1] |
| k + 1 | 1 | 2 |
| Each word head | [1, k + 1] | Its exact bit |
| Every continuation | 1 | Its exact bit |

The only third symbol is the marker 2. Every row uses the same
fixed per-state sensor. Gaps count positive integer ticks after
the first observation. They are chosen independently within the
specified intervals.

## Why the answers coincide

**From text to log.** Pad a common superstring of length at most
`k` to exactly `k` by appending zeros. On a cycle of `n = k + 1`
states, put the marker at state zero and the text at states 1
through `k`. Start at zero and follow the prescribed unit delays
back to zero. Choose any occurrence of each word in the text.
To move from state `s` to the next occurrence's first position `t`,
take `t − s` ticks if `s < t` and `n − s + t` otherwise. This lies
in `[1, n]`, with a full lap when `s = t`. Consecutive letters of
that word use one tick each. Taking point intervals for the sensor
gives a valid explanation.

**From log to text.** Consider any fitting orbit with `n ≤ k + 1`
states, numbered from zero in first-visit order. Its first `n`
readings visit every state. Only state zero admits the marker,
because all other initial readings lie in `[0, 1]`. The marker at
row `k + 1` therefore revisits zero. Its predecessor must be the
last state and the orbit's cycle must start at zero. If `n ≤ k`,
the unit delay at row `n` would already return to the marker while
the log demands `[0, 1]`. Thus `n = k + 1`.

Read the lower endpoints of sensor bands 1 through `k`. They are
bits in Makoto's integer model. Every requested bit fixes its entire
visited band to the exact value. A word continuation must advance
to the next text position because crossing the marker would emit
2. Each requested word consequently occurs as a contiguous linear
substring. The argument also works for a fixed **real-valued**
sensor. Positions used by exact readings are forced to zero or
one. Set every remaining nonbinary position to zero. No required
occurrence changes. This last observation is mathematical, while
the checked Makoto implementation uses `i64` endpoints.

The construction uses `O(k + L)` rows and state indices of
`O(log(k + 2))` bits. To reduce a binary-encoded bound without
expanding an enormous `k`, first replace it with `min(k, L)`.
Concatenating all words always fits at length `L`. A word longer
than `k` is a negative instance, and the encoding still rejects
it. The implementation keeps the caller's exact `k`, so callers
using the size bound should apply the clamp before allocation.
All buffers and sizes must be representable on the host. The
polynomial bound concerns the encoding. Search may still take
exponential time.

## Checked statements

- [`item`](src/splice.mkt) specifies each encoded row. `encode`
  validates the input, writes the log and checks it against those
  rows before returning success.
- `contains` uses the lower endpoints at 1 through `k` as the text
  and `path[k + 2 + j].state` as the one-based position of input
  bit `j`. Only these fields carry source data. It demands an exact
  match at each position and adjacent positions inside each word.
- [`cycle` and `decode`](src/splice.proof.mkt) prove the necessary
  cycle shape and `contains` for **every** capped `wander::explains`
  witness of an `encoded` log.
- [`lift`](src/splice.proof.mkt) proves `wander::explains` from
  `encoded`, `contains` and `canonical`. Canonical completion sets
  the other fields to point bands, the marker, the prefix path and
  the positive delays above, leaving all source fields unchanged.
  `delay` proves the distance formula and its destination.
  `realize` performs this completion in place given exactly `k + 1`
  sensor slots. It replays the result with `wander::check`. A status
  of zero means construction or replay failed.
- The two source and log predicates express a certificate reduction.
  The proof of `lift` takes the filled fields as premises. The
  buffer-writing functions guarantee correctness on success. Their
  contracts allow a failed check. The finite tests below check for
  unexpected failures as well as incorrect positive answers.

The [`overlap` example](src/splice.mkt) fills in positions for
`01`, `10` and `1` inside `010`. It exercises a full-lap jump,
a backward jump, and a deliberately incorrect placement.

## Differential checks

The [native driver](bench/src/main.mkt) enumerates every ordered
pair of nonempty binary words of lengths 1 through `k`. Its
independent oracle tries each length-`k` binary text using ordinary
substring searches. It lifts every positive case into an explanation.
Each `wander::learn` mode gets 50,000 row attempts. Successful fits
must replay and yield a text containing both words when read back.
Any budget stop, failed lift, bad witness, or difference from the
oracle makes the driver exit nonzero.

| k | Distinct words | Ordered pairs | Fits | No fit |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 2 | 4 | 2 | 2 |
| 2 | 6 | 36 | 20 | 16 |
| 3 | 14 | 196 | 98 | 98 |
| 4 | 30 | 900 | 370 | 530 |
| Total | | 1,136 | 490 | 646 |

The table includes duplicate words, overlaps and unused padding.
Additional controls check an overlong word and a match possible
only across the marker. The theorem covers any number of words.

## Native measurements

Three launches on a shared Apple M2 Ultra running macOS 27.3 each
used a 512 KiB stack limit. Each launch ran 12 trials with all six
call orders appearing twice. Each timed batch checked every answer
against the table above. All three paths include encoding and
validating the log. The oracle also builds and checks the canonical
witness for each successful case. Both learner modes include
replay and substring checks for successful fits.

| Method | Tables per batch | Median µs per case |
| --- | ---: | ---: |
| Enumerate texts, lift positives | 32 | 1.43 |
| Basic `wander::learn` | 1 | 50.62 |
| Fast `wander::learn` | 16 | 2.04 |

The median of the 36 **paired** basic-to-fast ratios was 18.0×.
Fast search won 35 comparisons. Per-launch median ratios were
17.51×, 17.0× and 18.0×. The host was heavily shared, with
substantial variation in wall time. The monotonic millisecond
clock measured batches of at least 6 ms. The small text oracle
benefits from having at most 16 candidate texts per case.

Kamotsu replayed 608/608 library obligations and 810/810 including
the driver. All 23 library tests and examples and all 26 in the
combined package agreed across interpreter, checked native, ASan
and TSan runs. Interpreter line coverage was 87/91 for the library
and 91/174 for the driver. Release runs exercise the complete
truth table and timing loops. The unreviewed stage S0 locked
rebuild reproduced the binary and certificate hashes. Independent
verification against the checkout replayed all 810 goals without
evidence cache or proof search.

## Reproduction

Use the pinned Makoto 0.2 tools from the repository root. The driver
uses I/O and a monotonic clock.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
src=examples/learn-iterate/wide-search
for d in . superstring superstring/bench
do
    mkdir -p "$out/$d"
    cp -R "$src/$d/Kamotsu.toml" "$src/$d/src" "$out/$d/"
done
lib="$out/superstring"
b="$lib/bench"
kamotsu --package "$lib" fmt --check
kamotsu --package "$lib" test --native --sanitize --coverage-report "$out/library.info"
kamotsu --package "$b" fmt --check
kamotsu --package "$b" test --native --sanitize --coverage-report "$out/lines.info"
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/splicebench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
shasum -a 256 -c "$out/first.sha256"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/policy.toml"
kamotsu --package "$src/superstring/bench" verify --policy "$out/policy.toml" --unreviewed "$bin.ofuda" "$bin"
for trial in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/run$trial"
done
```

The first output line lists positive counts in ascending order
of `k`. Each subsequent line gives the trial index, three batch
sizes in complete tables, then three durations in milliseconds.
Columns follow oracle, basic and fast order.
