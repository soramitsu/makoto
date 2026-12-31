# Learn from a linked history

The Makoto 0.2 [record](src/history.spec.mkt) stores a reading and an optional
link to an older reading. [`history::score`](src/history.mkt) takes a shared
borrow of that record. It doubles the newest reading and adds the previous
one, counting a missing reading as zero. The original `preview` calls `score`
and has the same exact contract.

## Fit and check the preview

[Bootstrap the self-hosted tools](../../toolchain/README.md), then run
these commands from the repository root.

```sh
out=$(mktemp -d)
sh toolchain/learn/general/learn.sh examples/learn-recursive \
  --item history::score --as history::preview \
  --inputs examples/learn-recursive/histories.json \
  --architecture affine --selection static --max-error 0 \
  --out "$out/package"
cat "$out/package/src/history.mkt" "$out/package/learn.json"
```

Static selection uses the cost model. The interpreter checks both
functions on all twelve histories and runs the package examples before
publishing the result. The report records the observed errors. Native
timing and proof replay are separate checks.

## What gets measured

[`histories.json`](histories.json) contains records with one or two readings.
The interpreter passes the complete records to the teacher. The fitter
uses three integer features.

| History, newest first | `root.value` | `root.tail?` | `root.tail.value` | Score |
| --- | ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 0 | 0 |
| 0, 0 | 0 | 1 | 0 | 0 |
| 28, 211 | 28 | 1 | 211 | 267 |

A presence bit distinguishes a zero reading from a missing one. An affine
model with weights `[2, 0, 1]` can omit the presence bit here. The guarded
version delegates longer histories to the original `score`. A four-reading
example checks that this fallback returns 19. See [learn-fold](../learn-fold/README.md)
for functions depending on every node.

## Supply other records

Use one shared argument of type `&Node`, `&Box<Node>`, or
`&Option<Box<Node>>`. The last form permits a JSON `null` root. Give every
field its declared name. Use JSON booleans for `bool`, integers within
range for signed or unsigned 8-, 16- and 32-bit payloads, and a nested
object or explicit `null` for each `Option<Box<Node>>` link. The
[binary tree example](../learn-tree/README.md) uses two links.

Supply 2 to 4096 rows in a JSON array up to 16 MiB. Each scalar and
optional presence bit consumes one of 16 feature columns. For this record
a history of eight readings needs 15 columns. A ninth reading in the input
file is rejected before fitting. Training data is never truncated.

## Learn a function of a signed vector

The [window module](src/window.mkt) takes a shared `Vec<i8>`. Its
[contract](src/window.spec.mkt) returns the difference between the last
and first readings, or zero for an empty vector. Continue from the first
example using the same shell variables.

```sh
sh toolchain/learn/general/learn.sh "$out/package" \
  --item window::drift --as window::preview --samples 256 \
  --architecture affine --max-error 0 --out "$out/both"
cat "$out/both/src/window.mkt"
```

Only the first and last values are needed. The learned function skips the
scan and handles an empty vector before indexing. For vectors longer than
4,096 elements it calls the original teacher. The [legacy native benchmark](../learn-shapes/README.md#check-native-selection)
also compares direct access and guarded implementations.
