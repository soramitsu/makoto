# Find a low-cost input

The [self-hosted search](search.sh) calls eleven Makoto functions from
this checkout. Give it a budget and an optional cost ceiling. It returns
the best input it measured and leaves the source and package lock alone.
Run the commands from the repository root with a C11 compiler and a
[bootstrapped seed](../../toolchain/README.md) in `target/toolchain` or
at `$MAKOTO_SEED`. The [package command](#search-a-checked-package)
also supports other objectives and guides.

## Try the two calibration problems

Search the entire unsigned 128-bit range. The [implementation](src/calibration.mkt)
measures distance to a [fixed-point setpoint](src/calibration.spec.mkt).

```sh
sh examples/learn-minimize/search.sh --item calibration::level \
    --probes 16 --at-most 0
```

The first three calls measure 2¹²⁷, zero and the largest unsigned 128-bit
integer. The fourth tests `245003304183075693693629717350873112248` and
returns zero. This search uses the fixed-width solver. With `--save`,
`--resume`, `--guide` or an arbitrary-precision type, the runner uses
the exact solver. Saving this example reaches the setpoint in three calls.

The second example accepts a signed pair. Try allowing 100 steps of
remaining travel, then hold the horizontal position fixed and allow 301.

```sh
sh examples/learn-minimize/search.sh --item calibration::alignment \
    --probes 16 --at-most 100
sh examples/learn-minimize/search.sh --item calibration::alignment \
    --bounds '[[-7000,-7000],[12000,15000]]' --at-most 301
```

The first run finds `[-7301,12803]` with cost 0. The second finds
`[-7000,12803]` with cost 301. Equal endpoints pin a coordinate. Use this
to keep a measurement or configuration fixed while changing other fields.

## Search beyond 128 bits

In a 0.2 package, use `BigInt` for signed integers or `BigUint` for
nonnegative integers. [`distance` and `loss`](../learn-bigint/src/cost.mkt)
use a setpoint just above 2²⁰⁰. Try an unsigned distance with no upper
bound and a signed loss whose minimum exceeds `u128::MAX`.

```sh
sh examples/learn-minimize/search.sh --item cost::distance \
    --bounds '[["340282366920938463463374607431768211456",null]]' --at-most 0
sh examples/learn-minimize/search.sh --item cost::loss \
    --probes 32 --at-most 340282366920938463463374607431768211463
```

Quote large coordinates in `--bounds` or an `--inputs` file. Pass
`--at-most` as a plain decimal integer. The comparison is exact.
A `null` endpoint defaults to that side of the coordinate's type range. Omitting
`--bounds` uses both defaults. The search expands into open ranges
heuristically and can miss the global minimum. Use `--inputs` instead
to limit queries to known candidates.

The search prints one JSON object. Check `best.input`, `best.value` and
`stop`. A numeric pool also reports `best.index` in the original array.
Each entry in `spans` is a maximum minus a minimum, or `null` for an
open side. If the search misses a requested ceiling, it still returns
the best measurement, sets `target_met` to false and exits with status 1.

## Inspect the search order

Add `--json` for a detailed report. Try the four measurements that reach
the calibration setpoint.

```sh
sh examples/learn-minimize/search.sh --item calibration::level \
    --probes 4 --at-most 0 --json
```

Read `report.model.observations` in order. Each entry has a decimal
`value`, a pool `index` or `null` for a box, and either the original
numeric `input` or the `features` used to rank a structured candidate.
Use its index to find that candidate in the input file. The report
includes reused measurements once. It excludes guide predictions and
the extra call that rechecks a saved winner.

`--json` leaves solver selection unchanged. Use `--save` to create a
resumable checkpoint. The [linked report](../../docs/learn-minimize.md#linked-search-reports)
uses the source digest of this checkout.

## Search records and arrays

Give one coordinate per scalar, in parameter, field and array index
order. The [layout tool](../../toolchain/learn/big/layout.mkt) reads the
function declarations at build time and generates the Makoto calls.

| Item | Declared argument | Coordinates |
| --- | --- | --- |
| [`meter::score`](../learn-general/src/meter.mkt) | `Pixel` | Red, green |
| [`pixels::opaque`](../metal-map/src/pixels.mkt) | `&[u8; 3]` | Red, green, blue |
| [`codec::decode`](../codec/src/codec.mkt) | `[u8; 2]` | Low byte, high byte |

Try three candidate pixels or pin both bytes of a little-endian word.

```sh
rows=$(mktemp)
printf '%s\n' '[[0,1],[1,0],[255,255]]' > "$rows"
sh examples/learn-minimize/search.sh --item meter::score --inputs "$rows"
sh examples/learn-minimize/search.sh --item codec::decode --bounds '[[52,52],[18,18]]'
```

The first command selects row 1 with a cost of 10. The second measures
4,660, the value of `0x1234`. A checkpoint keeps the parameter type
alongside the flattened inputs. The two-byte array and the two-field
record have distinct identities even though both use two byte coordinates.

## Search byte sequences

[`samples::energy`](../learn-shapes/src/samples.mkt) accepts a borrowed
byte slice. Give it a list of candidate sequences with `--inputs`.

```sh
data=$(mktemp)
printf '%s\n' '[[250,255],[0],[1,1,1,1]]' > "$data"
sh examples/learn-minimize/search.sh --item samples::energy \
    --inputs "$data" --at-most 2
```

This selects row 1, the sequence `[0]`, with cost 2. Look up `best.index`
in the original list. The report leaves `best.input` null. Each candidate
keeps its index even when two rows are identical or have the same search
features. Keep the list in the same order when resuming.

Use 2 to 4,096 rows in a file of at most 16 MiB. A row can be empty or
contain up to 4,096 JSON integers from 0 to 255. The whole list can
contain up to 262,144 readings.

## Search signed readings

[`window::drift`](../learn-recursive/src/window.mkt) subtracts the first
reading from the last and returns zero for an empty row. The same row
and file limits apply as for byte sequences. Each reading must be a JSON
integer between −128 and 127.

```sh
data=$(mktemp)
printf '%s\n' '[[],[-128,127],[127,-128]]' > "$data"
sh examples/learn-minimize/search.sh --item window::drift \
    --inputs "$data" --at-most -255
```

The winning row has index 2 and cost −255. This command takes extra
build time because it stages a [development compiler](../../toolchain/maintainer/signed-bytes/build.sh)
with support for shared `Vec<i8>` parameters in a temporary directory.
It requires `patch` and leaves the qualified compiler and package tools
unchanged. For repeated runs, build once and use the resulting executable.

```sh
work=$(mktemp -d)
sh toolchain/learn/big/build.sh "${MAKOTO_SEED:-target/toolchain/makoto-seed}" "$work/search" search
"$work/search" --item window::drift --inputs "$data" --probes 3
```

## Search reading histories

[`history::score`](../learn-recursive/src/history.mkt) doubles the newest
reading and adds the preceding reading, if present. Try the twelve
[sample histories](../learn-recursive/histories.json).

```sh
sh examples/learn-minimize/search.sh --item history::score \
    --inputs examples/learn-recursive/histories.json
```

The first measurement reaches the smallest possible cost, zero. Look up
`best.index` (0) in the original file. The reported spans cover all twelve
histories, including those the search never had to measure.

Supply 2 to 4,096 histories in a JSON array of at most 16 MiB.
Each node has a byte `value` and a `tail` holding the next node or `null`.
For example, `{"value":6,"tail":{"value":7,"tail":null}}` scores 19.
The search accepts up to eight nodes per history. It uses a presence bit
for each optional reading so it can distinguish an absent tail from a
reading of zero. Deeper readings affect ranking and checkpoint identity.

## Search directed graphs

[`network::influence`](../learn-shapes/src/network.mkt) measures one
root per graph. List the byte value of each node in `nodes`. Use
zero-based indices for the root and both ends of each directed edge.

```sh
graphs=$(mktemp)
cat > "$graphs" <<'JSON'
[
  {"nodes":[10,20,30],"edges":[[1,0],[2,0]],"root":0},
  {"nodes":[7],"edges":[],"root":0}
]
JSON
sh examples/learn-minimize/search.sh --item network::influence \
    --inputs "$graphs" --at-most 14
```

The first root receives 20 and 30 on top of its own doubled value of
20, for a cost of 70. The isolated node costs 14 and wins at index 1.
Every outgoing edge adds one. A self-loop contributes in both directions,
and repeated edges count each time. Preserve the order of the graphs,
nodes and edges when resuming.

## Try a guide

A guide proposes inputs. The search measures each proposal with the
objective before it can improve the result. Try a rounded calibration
point with a budget of two measurements.

```sh
sh examples/learn-minimize/search.sh --item calibration::alignment \
    --guide estimate::alignment --probes 2 --at-most 4
```

The guide gives `[-7300,12800]` a score of zero. The objective measures
four there, so the second probe meets the ceiling. The report counts
1,024 guide calls separately in `guide.evaluations`. Use a guide when
its predictions cost less than the measurements they save.

| Objective | [Guide](guides/estimate.mkt) | What it uses |
| --- | --- | --- |
| `calibration::alignment` | `estimate::alignment` | Distance to the rounded point |
| `codec::decode` | `estimate::high` | High byte of the word |
| `samples::energy` | `estimate::second` | Second byte, or zero for a shorter sequence |

## Continue a search later

The default item is `cost::loss`. Keep its measurements in a file,
inspect them and add eight calls. Only the best retained input is measured
again. A changed result stops the search. To continue a different item,
repeat `--item`. For a candidate pool, repeat `--inputs FILE` as well.
Repeat `--guide` to continue with the same guide. Omit it to continue
without predictions. The checkpoint contains only measured costs.
Add `--json` to the [inspection command](inspect.sh) for JSON output.

```sh
run="$(mktemp -d)/run.json"
sh examples/learn-minimize/search.sh --probes 4 --save "$run"
sh examples/learn-minimize/inspect.sh "$run"
sh examples/learn-minimize/search.sh --probes 8 --resume "$run" --save "$run"
```

Resume each file with the runner that created it. This example records
a digest of the objective source and its companions. Kamotsu uses the
checked model identity. The inspector reads both formats.

## Check an objective in a frozen package

The [admission check](../../toolchain/learn/big/admit.sh) uses the
self-hosted package driver and seed. From the repository root, create
a new source lock and check the 128-bit calibration objective.

```sh
work=$(mktemp -d)
target/toolchain/makoto-package freeze examples/learn-minimize "$work/source.lock"
sh toolchain/learn/big/admit.sh examples/learn-minimize "$work/source.lock" calibration::level
```

The expected line is `eligible calibration::level`. Reuse the same
lock to catch changes anywhere in the resolved package. To check a
guide as well, append its `module::function` name. The check accepts a
[subset of scalar functions](../../docs/learn-minimize.md#frozen-package-admission)
including `for` loops with literal bounds. Each objective or guide call
can include up to 65,536 iterations across nested loops and helpers.
It never executes the package, measures a cost or certifies a release.

## Search a frozen library

To run the objective, reuse the source lock from the preceding example.
Use a trusted local library. This command compiles and runs native code.

```sh
sh examples/learn-minimize/search.sh --locked examples/learn-minimize "$work/source.lock" \
    --item calibration::level --probes 4 --at-most 0 --json
```

The runner measures a cost of zero at
`245003304183075693693629717350873112248`. Put `--locked DIR SOURCE_LOCK`
first and select the objective with `--item`. Supply `--guide MODULE::FN`
to compile a guide from the same library. The usual box, candidate list,
checkpoint and report options apply. Keep the source lock and the search
checkpoint in separate files.

A failed guide check costs one prediction and leaves the probe budget
intact. The solver keeps earlier measurements and can use later predictions.
A failed check while measuring the objective stops the search with exit
status 101. Guided builds use a local worker and require the single-threaded
entry point described in [Evaluating a frozen library](../../docs/learn-minimize.md#evaluating-a-frozen-library).

The [locked runner](../../docs/learn-minimize.md#evaluating-a-frozen-library)
needs the bootstrapped `makoto-seed`, `makoto-package` and `makoto-checked`.
Set `MAKOTO_SEED`, `MAKOTO_PACKAGE` and `MAKOTO_CHECKED` to select their paths
outside `target/toolchain`. Its reports identify the resolved source stream.
Package proofs and releases still require the checked package workflow.

For repeated measurements, build the runner once and vary the search
options. The build checks the source lock. The resulting executable
continues using those frozen functions even if the package changes.

```sh
sh toolchain/learn/big/build.sh target/toolchain/makoto-seed "$work/level" \
    search-locked examples/learn-minimize "$work/source.lock" calibration::level
"$work/level" --item calibration::level --probes 4 --at-most 0
"$work/level" --item calibration::level --probes 8 --json
```

## Search a checked package

Use a complete [Makoto installation](../../toolchain/README.md) on a
64-bit POSIX host. Keep `bin/kamotsu` and `libexec/makoto/learn-minimize`
from the same build. The [package command](../../toolchain/learn/minimize_command/lmin_command.mkt)
checks the package before it calls the objective. The linked examples above
run separately from package proof and release checks. Use [source synthesis](../../docs/learn.md) if you
want to replace a function body.

In Kamotsu, `--guide MODULE::FN` can also name a cheap
approximation with the same parameters. It proposes inputs. The result still
comes from the original function. See [the details of both
options](../../docs/learn-minimize.md#save-inspect-and-resume-a-search).

### Choose a domain

The objective must be a total, pure Makoto function with no preconditions,
at least one parameter and one executable integer result. It can be private.
A public function also needs a sealed postcondition. Its entire package must pass the ordinary compiler and proof
checks. Functions can branch, combine inputs and use loops. A function
returning several quantities can expose a scalar cost through a wrapper.
For example, a wrapper can assign a penalty to an unacceptable configuration.

| Domain | How Kamotsu interprets the inputs |
| --- | --- |
| Default | The full range of every scalar coordinate. A `u128` and an `i128` together give 2²⁵⁶ possible settings. |
| `--bounds JSON` | One inclusive `[minimum, maximum]` pair per coordinate. Both endpoints must fit the type. |
| `--inputs FILE` | Choose among the supplied rows only. The reported index is zero-based in the original JSON array. |

The first two modes accept values and shared references to booleans,
machine integers (including `usize`), `BigInt` and `BigUint`. You can mix
these types in parameters, nonempty fixed arrays and nonempty named
nongeneric Copy records. Flatten in parameter, field and
array index order, with 1–256 coordinates and up to 32 nesting levels.
Use a 0.2 package for `i128`, `u128`, `BigInt` or `BigUint`.
For JSON bounds and numeric rows,
use 0 and 1 or JSON booleans for boolean coordinates. Quote wide integers
as decimal strings to preserve every digit. Values outside the range from
`i64::MIN` to `u64::MAX` require strings.

Use `--inputs` for distinct numeric rows in that same order or for Learn's
[fixed encoders for variable-sized data](../../docs/learn.md#train-on-variable-sized-arguments),
including scalar sequences, simple directed graphs and supported recursive
records. Supply 2–4,096 rows in at most 16 MiB. The encoders' element,
feature and size limits still apply. This mode reads and validates the pool
before making any queries. Different structures can share one feature
vector, so the search keeps their original indices separate.

### Read the package result

* `--probes N` sets a maximum of 1–1,024 objective evaluations, default
  64. Package loading, proof replay and checking specification examples
  are separate. A probe can be expensive. This is a call budget without a
  wall-clock deadline.
  With `--resume` it counts additional evaluations.
* `--at-most VALUE` stops at the first measured result less than or equal
  to the decimal threshold. It must fit the return type. Exit status 0 means
  success. Status 1 with a result means the search missed the threshold.
  The best measurement is still available. Status 1 without a result
  indicates a refusal or failure. Invalid command syntax returns 2.
* With no threshold, the command returns the lowest measured result.
  A value at the return type's minimum stops the search immediately.
  `BigUint` has minimum zero. `BigInt` has no minimum.
  Running out of distinct points also stops it. Ties retain the first
  measurement. Increasing the budget extends the same deterministic search.
  The arbitrary-precision search also uses the threshold as a hint, so
  changing it can change the calls.
* The fixed-width source synthesis modes keep their existing type limits.
  For minimization omit `--as`, `--max-error`,
  `--selection` and `--out`. Use `--expect-review DIGEST` to pin the
  reviewed package interface.

For machine-readable package output, select the `learn` record from the JSON lines.

```sh
k=$(command -v kamotsu)
"$k" --message-format json --package examples/learn-minimize learn \
    --item calibration::level --minimize --at-most 0
```

Its `report` uses schema `makoto.learn.minimize.v1`. Check `best.value`,
`best.input` (numeric coordinates) or `best.index` (pool), `evaluations`,
`target_met` and `stop`. The stop reason is `target`, `type-minimum`,
`budget` or `exhausted`. If the last allowed call uses the final available
point, the budget takes precedence for machine integers. The
arbitrary-precision search reports exhaustion. The report includes
the objective and source identities, model spans and ordered measurements.
Costs, numeric coordinates and finite spans use decimal strings. An
unbounded endpoint or span appears as `null`. `resumed`, `guide` and
`unbounded_evidence` are `null` unless they apply. Encoded features
are offsets from `domain.feature_min`. Keep the original pool with its digest
to recover structured data by index.

The compiler checks the declared contracts. The model makes heuristic
predictions. A budget miss leaves unmeasured inputs unresolved. See the
[review and benchmarks](../../docs/learn-minimize.md) for the algorithm,
Makoto interfaces and limits on what can be inferred from a few calls. The
[integer benchmark](scaling/ranges/README.md) measures first hits across
8 to 128 bits and a mixed box with a pinned coordinate. The
[large-scale benchmark](scaling/README.md) compares Learn with five other
solvers and measures how quickly they meet a target as dimension grows.
