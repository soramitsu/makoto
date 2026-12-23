# Learning conditional numerical responses with grouped probes

These private native Makoto modules learn a `u32` function of a record
from calls on locally generated objects. Every read coordinate can help
define a region, contribute to the output there, do both or do neither.
There is no designated selector, modulus search or test for an answer
equal to an input byte.

## Application interface

The classroom example lives in `research/learn_spots/probes` in the
sibling workspace. First run the `paths` source analyzer with the record
encoder. Provide the sorted addresses as `READS`, their number as
`READ_COUNT`, the record size as `FIELDS` and a `PROBE_BUDGET` in calls.
The design supports 1–256 unique byte columns. Include [predict.mkt](predict.mkt),
[design.mkt](design.mkt), [fit.mkt](fit.mkt) and [export.mkt](export.mkt).
Implement `label(point: &[u8; READ_COUNT], serial: usize) -> u32` to
build one full input with the supplied bytes and invoke the local teacher.
The serial number is for varying the background.

```makoto
let mut model = blank_model();
let mut report = new_report();
let code = fit(&mut model, &mut report);
if code != 0 { return code; }
export_model(&model);
```

A successful run checks the stored discovery responses and two new
simultaneous changes per region. The latter calls count as training.
Status 1 means the call budget ran out, 2 means too many regions,
3 means group decoding or a local check failed, and 4 means a discovery
answer disagreed. Discard the model on any failure.

## What is learned

1. Vary each byte on two backgrounds. Values 0, 1 and 2 give the first
   two finite differences. Test their quadratic extrapolation at 3, 63,
   127, 191 and 255. If either background disagrees, complete both
   sweeps, retaining the existing observations. Group values that returned
   the same pair of whole words. The class table can represent irregular
   sets of byte values. Axes that passed the initial test keep one class.
2. Form joint regions from the learned classes. Inside each region, use
   each value's rank among members of its class. For a rank r, the local
   contribution is `first * r + second * r * (r - 1) / 2`, with the
   triangular number computed before multiplying by the second difference.
   Sum contributions and an anchor using wrapping u32 arithmetic.
3. Estimate the contributions with simultaneous changes. Each column
   gets a distinct eight-bit identifier based on its position in the
   sorted list. These bits describe which columns to change in a query.
   They do not encode observed data or output bits. Measure the
   first two steps with all eligible columns changed, then with subsets
   picked by the identifier bits. If a subset gives a change different
   from both zero and the total, recursively resolve it and its complement.
   Otherwise the subset responses identify a single effect, or none.
4. The exported `restore()` contains the learned classes and local
   coefficients. Inference requires only the plan constants,
   [predict.mkt](predict.mkt), the exported model and a new full row.
   Call `predict(&model, &row)`.

## Data bound and limitations

For R read columns the two sweeps cost at most 512R calls. There are
at most R joint regions. Each costs one anchor, two simultaneous steps
and two joint checks. The global allowance of 4R group visits costs at
most 16 calls each. Together these give an upper bound of **581R calls**.
The implementation checks both the region count and group allowance,
and `ask` enforces the configured budget before every teacher call.
The bound is on examples. Constructing a row, finding class members
and storing coefficients have separate time and space costs.

The method assumes that the two backgrounds expose useful distinctions,
that the number of regions and contributing groups stays small, and
that the within-region response is additive and quadratic in class ranks.
Unseen interactions and cancellation of simultaneous changes can fool
the finite checks. A successful fit is empirical evidence.
