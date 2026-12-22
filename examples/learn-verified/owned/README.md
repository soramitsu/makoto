# Time owned graph and tree outputs

This [Makoto benchmark](src/main.mkt) compares two ways to materialize a
known number of repeated rows. The production [writer](../src/repeat.mkt)
reserves once and pushes rows in a simple loop. The alternative reserves
once and copies blocks of 16 rows plus any tail. An empty result needs
no reservation.

| CSV model | Row | Production function |
| --- | --- | --- |
| `graph` | One byte | `repeat::graph` |
| `tree` | Array of two bytes | `repeat::tree` |
| `packed` | One `u16` with supply low and demand high | `repeat::packed` |

The [contracts](../src/repeat.spec.mkt) prove that a nonempty request
returns its full length or an empty vector of capacity zero. They also
prove every returned scalar byte or packed word. For pair-shaped rows
the native source proof covers the output length and capacity. The
benchmark separately checks both bytes of every tested pair.

## Run

Start in the repository root with the Makoto 0.2 tools on the path.
This creates a disposable local release with no human review.

```sh
pkg=examples/learn-verified
out="$(mktemp -d)"
mkdir "$out/owned"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$out/"
cp -R "$pkg/owned/Kamotsu.toml" "$pkg/owned/src" "$out/owned/"
kamotsu --package "$out/owned" build --release --native-proofs --unreviewed
"$out/owned/target/release/ownedbench" > "$out/owned.csv"
cat "$out/owned.csv"
```

Before timing, the executable checks both implementations against
expected values for all 256 supply bytes, with complementary demand, at
lengths 0, 1, 15, 16, 17, 31, 32, 33, 765, 767 and 1,538. It then checks
the two tree formats on all 65,536 supply and demand pairs at length 17.
The oracle decodes the low and high bytes of the packed words separately.

## Interpret the measurements

The benchmark runs 16 pairs per workload, alternating which implementation
goes first. Both sides see the same changing inputs. Each timed call
checks the output length and reads a changing row into a checksum. A
mismatch, allocation failure or zero elapsed time fails the run.

`max_rows` is the upper of two consecutive lengths, except that the
one-row workload always emits exactly one row. Each CSV row gives
elapsed milliseconds for `calls` invocations of each side. For each
model and size, take the median of the 16 `block_ms / push_ms` ratios.
Ratios above one favor the simple production loop. Short workloads are
particularly sensitive to clock resolution and machine load.
