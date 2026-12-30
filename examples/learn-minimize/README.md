# Find a low-cost input

Give `kamotsu learn --minimize` a checked function, a budget and optionally
an acceptable output. It queries the function, updates a model after each
measurement and returns the best input it actually tested. It leaves the
source and lock alone. Use [source synthesis](../../docs/learn.md) if you
want to replace a function body.

## Try the two calibration problems

From the repository root, use an installed legacy Kamotsu executable to
search the entire unsigned 128-bit range. The [implementation](src/calibration.mkt) measures distance
to a [fixed-point setpoint](src/calibration.spec.mkt).

```sh
k=$(command -v kamotsu)
"$k" --package examples/learn-minimize learn --item calibration::level \
    --minimize --probes 16 --at-most 0
```

The first three calls test the midpoint and both extremes. Their costs
suggest a change in slope at `245003304183075693693629717350873112248`.
The fourth call tests that exact setting and returns zero. The search
uses only observed costs. It has no access to the location of the setpoint
through the model.

The second example accepts a signed pair. Try allowing 100 steps of
remaining travel, then hold the horizontal position fixed and allow 301.

```sh
"$k" --package examples/learn-minimize learn --item calibration::alignment \
    --minimize --probes 16 --at-most 100
"$k" --package examples/learn-minimize learn --item calibration::alignment \
    --minimize --bounds '[[-7000,-7000],[12000,15000]]' --at-most 301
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
"$k" --package examples/learn-bigint learn --item cost::distance \
    --minimize --bounds '[["340282366920938463463374607431768211456",null]]' --at-most 0
"$k" --package examples/learn-bigint learn --item cost::loss \
    --minimize --probes 32 --at-most 340282366920938463463374607431768211463
```

Quote large coordinates in `--bounds` or an `--inputs` file. Pass
`--at-most` as a plain decimal integer. The comparison is exact.
When any coordinate or the result uses a big integer, a `null` endpoint
defaults to that side of the coordinate's type range. Omitting
`--bounds` uses both defaults. The search expands into open ranges
heuristically and can miss the global minimum. Use `--inputs` instead
to limit queries to known candidates.

Here a search that finds no threshold to stop at also reports when the cost
was still falling at the farthest inputs it measured. Such a cost may have
no minimum at all.

## Continue a search later

The self-hosted [search](search.sh) runs `cost::loss` from the big integer
example. Keep its measurements in a file, look at them and add eight calls. No
saved input is measured again except the best one. A different value
stops the search. Both the search and [inspector](inspect.sh) need a C11 compiler and
a [bootstrapped seed](../../selfhost/README.md) in `target/selfhost` or
at `$MAKOTO_SEED`. Add `--json` to the inspection command for JSON output.

```sh
run="$(mktemp -d)/run.json"
sh examples/learn-minimize/search.sh --probes 4 --save "$run"
sh examples/learn-minimize/inspect.sh "$run"
sh examples/learn-minimize/search.sh --probes 8 --resume "$run" --save "$run"
```

Resume each file with the runner that created it. This example records
a digest of the objective source and its companion. Kamotsu uses the
checked model identity. The inspector reads both formats.

In Kamotsu, `--guide MODULE::FN` can also name a cheap
approximation with the same parameters. It proposes inputs. The result still
comes from the original function. See [the details of both
options](../../docs/learn-minimize.md#save-inspect-and-resume-a-search).

## Choose a domain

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
data="$(mktemp)"
printf '%s\n' '[[250,255],[0],[1,1,1,1]]' > "$data"
"$k" --package examples/learn-shapes learn --item samples::energy \
    --minimize --inputs "$data" --at-most 2
```

This selects row 1, the sequence `[0]`, with measured cost 2.

## Read the result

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

For machine-readable output, select the `learn` record from the JSON lines.

```sh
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
