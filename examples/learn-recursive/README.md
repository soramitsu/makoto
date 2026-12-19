# Learn from a linked history

The Makoto 0.2 [record](src/history.spec.mkt) stores a reading and an optional
link to an older reading. [`history::score`](src/history.mkt) takes a shared
borrow of that record. It doubles the newest reading and adds the previous
one, counting a missing reading as zero. The original `preview` calls `score`
and has the same exact contract.

## Fit and time the preview

From the repository root, follow the [build prerequisites](../../README.md#build-from-source)
and run the following commands.

```sh
export CARGO_TARGET_DIR="$PWD/target/learn-demo"
cargo build --locked --release -p kamotsu -p makotoc
tools="$CARGO_TARGET_DIR/release"
out="$(mktemp -d)"
"$tools/kamotsu" --package examples/learn-recursive learn \
  --item history::score --as history::preview \
  --inputs examples/learn-recursive/histories.json \
  --architecture auto --selection native --max-error 0 \
  --out "$out/package"
cat "$out/package/src/history.mkt" "$out/package/learn.json"
"$tools/kamotsu" --package "$out/package" test --native
```

The native benchmark times checked candidates and the teacher on the same
twelve histories. See `learn.json` for the timing pairs and selected model.
The teacher already performs little work, so a speedup is not guaranteed.

## What gets measured

[`histories.json`](histories.json) contains records with one or two readings.
Kamotsu constructs typed arguments to run the teacher and extracts three
integer features in parallel.

| History, newest first | `root.value` | `root.tail?` | `root.tail.value` | Score |
| --- | ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 0 | 0 |
| 0, 0 | 0 | 1 | 0 | 0 |
| 28, 211 | 28 | 1 | 211 | 267 |

A presence bit distinguishes a zero reading from a missing one. An affine
model with weights `[2, 0, 1]` can omit the presence bit here. The guarded
version delegates longer histories to the original `score`. The exact
contract also lets Kamotsu try direct field access. Proof replay checks
both versions and native timing chooses between them. A four-reading
example checks the result of 19. See [learn-fold](../learn-fold/README.md)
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
"$tools/kamotsu" --package "$out/package" learn \
  --item window::drift --as window::preview --samples 256 \
  --architecture affine --max-error 0 --out "$out/both"
cat "$out/both/src/window.mkt"
"$tools/kamotsu" --package "$out/both" test --native
```

Only the first and last values are needed. The learned function skips the
scan and handles an empty vector before indexing. The exact contract
lets the direct version use endpoints even on vectors longer than 4,096.
The [native benchmark](../learn-shapes/README.md#check-native-selection)
exercises this example alongside the linked history.
