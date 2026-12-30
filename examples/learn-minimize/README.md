# Find a low-cost input

The [self-hosted search](search.sh) calls seven Makoto functions from
this checkout. Give it a budget and an optional cost ceiling. It returns
the best input it measured and leaves the source and package lock alone.
Run the commands from the repository root with a C11 compiler and a
[bootstrapped seed](../../selfhost/README.md) in `target/selfhost` or
at `$MAKOTO_SEED`. The [package command](#search-a-checked-package)
also supports other objectives and guides.

## Try the two calibration problems

Search the entire unsigned 128-bit range. The [implementation](src/calibration.mkt)
measures distance to a [fixed-point setpoint](src/calibration.spec.mkt).

```sh
sh examples/learn-minimize/search.sh --item calibration::level \
    --probes 16 --at-most 0
```

The first calls measure 2¹²⁷ and its immediate predecessor. The third
tests `245003304183075693693629717350873112248` and returns zero. The
search uses only observed costs. The self-hosted example uses the
arbitrary-precision solver for all seven functions. The legacy package
command uses a separate fixed-width solver that takes four calls here.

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

## Search records and arrays

Give one coordinate per scalar, in parameter, field and array index
order. The [layout tool](../../selfhost/learn/big/layout.mkt) reads the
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

For [`samples::energy`](../learn-shapes/src/samples.mkt), supply at least
two byte arrays with `--inputs`. Each array can hold up to 4,096 bytes.
The search ranks rows by seven features and measures the original bytes.

```sh
rows=$(mktemp)
printf '%s\n' '[[255,230],[0],[1,1,1]]' > "$rows"
sh examples/learn-minimize/search.sh --item samples::energy --inputs "$rows"
```

Row 1 wins with a cost of 2. Use `best.index` to look up the original
array. For this item `best.input` is `null`. Keep the rows in the same
order when resuming, including duplicates.

## Continue a search later

The default item is `cost::loss`. Keep its measurements in a file,
inspect them and add eight calls. Only the best retained input is measured
again. A changed result stops the search. To continue a different item,
repeat `--item`. For a candidate pool, repeat `--inputs FILE` as well.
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

## Search a checked package

Use an installed legacy Kamotsu executable for a checked function in a
package. The linked examples above do not perform package proof
or release checks. Use [source synthesis](../../docs/learn.md) if you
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

```sh
k=$(command -v kamotsu)
data="$(mktemp)"
printf '%s\n' '[[250,255],[0],[1,1,1,1]]' > "$data"
"$k" --package examples/learn-shapes learn --item samples::energy \
    --minimize --inputs "$data" --at-most 2
```

This selects row 1, the sequence `[0]`, with measured cost 2.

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
Rust API and limits on what can be inferred from a few calls. The
[integer benchmark](scaling/ranges/README.md) measures first hits across
8 to 128 bits and a mixed box with a pinned coordinate. The
[large-scale benchmark](scaling/README.md) compares Learn with five other
solvers and measures how quickly they meet a target as dimension grows.
