# How does integer width affect the first satisfactory input?

> This page describes the solver at commit `f477f622`. The current solver
> hits [2,042 of these cases](../regions/README.md#integer-benchmark).

With a 256-call limit, Learn closed **90% of the starting gap on 1,668 of
2,496 cases**. Uniform random search reached the same target on 753.
The landscape mattered more than width in this sample. Learn hit all
384 one-axis wells and only 24 of 448 eight-axis wells. On the hidden
point test it found all 64 eight-bit answers and **none** of the 320
wider ones. No amount of improvement on a smooth control establishes
a guarantee for arbitrary functions.

## Reproduce

Run from the repository root. The first command checks out the solver
that produced this archive. The [Rust example](../../../../crates/makoto-learn/examples/minimize/ranges.rs)
calls the production [minimizer](../../../../crates/makoto-learn/src/minimize.rs).
The [reader](../ranges.py) uses the Python standard library. To check
the [archived trials](trials.csv.gz) alone, run the last command.

```sh
work=$(mktemp -d)
git worktree add --detach "$work/makoto" f477f622
(cd "$work/makoto" && cargo run --release --locked --offline -p makoto-learn --example minimize -- --ranges) > "$work/trials.csv"
gzip -dc examples/learn-minimize/scaling/ranges/trials.csv.gz | cmp - "$work/trials.csv"
python3 -S examples/learn-minimize/scaling/ranges.py "$work/trials.csv"
python3 -S examples/learn-minimize/scaling/ranges.py
git worktree remove "$work/makoto"
```

The two runs on aarch64-apple-darwin with rustc 1.95.0 produced identical
CSV bytes. The uncompressed SHA-256 was
`640cd4ea31e8a8112ff6c9bc1c78b6dbffd201b86699a75a7e5885b15607d48f`.
The report counts objective calls. It excludes timings so the raw rows
can be compared directly. Search proposals use floating point internally,
so check for differences on other toolchains or architectures.

```sh
cargo test --release --locked --offline -p makoto-learn --example minimize
(cd examples/learn-minimize/scaling && python3 -B -S -m unittest test_ranges)
```

## Results

Each entry gives Learn / random. The same 2,496 cases appear at all
three targets. Every miss contributes 256 calls to the mean.

| Gap closed | Hits by 16 | Hits by 64 | Hits by 256 | Mean calls |
| ---: | ---: | ---: | ---: | ---: |
| 50% | 1,313 / 767 | 2,080 / 1,086 | 2,150 / 1,561 | 52.10 / 130.55 |
| 90% | 771 / 263 | 1,371 / 558 | 1,668 / 753 | 113.46 / 193.32 |
| 99% | 770 / 66 | 1,160 / 143 | 1,310 / 482 | 139.84 / 227.20 |

**Hits by 256 calls at 90% gap closure**. Each cell covers 64 shifts.
The mixed box has eight movable axes, so only the block objectives apply.

| Bits per axis | Distance | Four wells | Hidden point | Ridge, 8D | Terraces, 8D | Wells, 8D |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 64 / 63 | 64 / 61 | 64 / 43 | 53 / 0 | 64 / 0 | 5 / 0 |
| 16 | 64 / 60 | 64 / 57 | 0 / 1 | 51 / 0 | 64 / 0 | 3 / 0 |
| 32 | 64 / 60 | 64 / 57 | 0 / 0 | 52 / 0 | 64 / 0 | 3 / 0 |
| 48 | 64 / 60 | 64 / 57 | 0 / 0 | 52 / 0 | 64 / 0 | 3 / 0 |
| 64 | 64 / 60 | 64 / 57 | 0 / 0 | 52 / 0 | 64 / 0 | 3 / 0 |
| 128 | 64 / 60 | 64 / 57 | 0 / 0 | 53 / 0 | 64 / 0 | 3 / 0 |
| Mixed | — | — | — | 51 / 0 | 64 / 0 | 4 / 0 |

The eight-bit hidden point can be found by exhausting all distinct
points. Uniform sampling permits repeats. At 99%, Learn hit 32/448
ridges, 446/448 terraces and 0/448 eight-axis wells. The same shifts
are reused across widths, so the totals describe this particular matrix.

## Protocol

Each movable coordinate ranges from zero through 2ᵇ − 1 inclusive.
The mixed box uses 8, 16, 32, 48, 64, 65, 96 and 128 bits, followed by
one axis pinned at zero. For each family and box, reset SplitMix64
to 42. Each of 64 centers uses two words per movable coordinate, low
word first. Keep the high b bits of each 128-bit draw. This pairs the
same normalized shifts across widths. Random proposals follow the same
rule with a separate stream seeded by `0x6d616b6f746f XOR instance`,
where instances start at one.

* **Distance** is the absolute error from the hidden center. **Needle**
  costs one everywhere except at that center, so all three ceilings are zero.
* **Wells** takes the cheapest circular distance to four equally spaced
  centers plus a penalty of 0, 1, 2 or 3 times 1/128 of the circumference,
  in order starting at the hidden center. **Wells8** sums eight such
  costs after scaling each to its axis width.
* **Ridge8** sums the magnitudes of the signed errors and adds eight times
  the sum of absolute differences between neighboring errors.
  **Terraces8** sums the number of whole sixteenths of an axis width
  between each coordinate and its center.

For the eight-axis sums, distances are computed exactly, then rounded
down in units of 2⁻¹²⁰ of the axis width before combining. On a 128-bit
axis this discards the lowest eight distance bits. The one-axis
objectives retain all bits. Every objective has a known zero minimum.

Each solver pays for the upper midpoint first. For midpoint cost M,
the three inclusive ceilings are `M / 2`, `M / 10` and `M / 100` rounded
down. Learn receives only the bounds, budget, ceiling and measured costs.
Random search draws uniformly with replacement after the midpoint.
Each solver stops on its first hit or at 256 calls. The CSV records
the best cost at return, the number of calls and a one-based
`first_hit` left empty on misses. A hit on call 256 counts.

An extra untargeted search checks every Learn run against the exact
prefix through the first qualifying observation or the cap. The runner
also checks distinct in-bounds proposals, the stop reason, callback
count and earliest best input. These controls and objective setup are
outside the charged runs. The reader checks all 14,976 rows for paired
starting costs, integer ceilings, consistent stopping and complete coverage.
