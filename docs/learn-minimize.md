# How quickly can Learn find a satisfactory input?

**Measure the first input that meets a cost ceiling.** If that takes too
long, return the lowest cost actually observed within the budget. This
criterion works even when the global optimum is unknown. The
[calibration walkthrough](../examples/learn-minimize/README.md) uses a
128-bit setting and a signed pair of controls.

A range can be enormous and easy to search. Four evaluations suffice for
the shifted absolute-distance example below. A much smaller range can be
hopeless. Suppose a function is 1 everywhere except for a single uniformly
hidden 0 among N inputs. Until a hit, every query tells us only that one
point failed. With B distinct queries, the hit probability is
`min(B / N, 1)`. For a full `u128` and 64 queries that is 2⁻¹²².
No choice of model removes this limitation for arbitrary functions.

## Literature review, December 2026

This is a focused review of work on threshold attainment, adaptive
sampling and low-cost local search. The selection emphasizes 2024–2026
papers, with earlier work for the foundations. The setting here is a
deterministic program with exact integer inputs and a single integer cost.
The distinctions below matter when applying results from continuous,
noisy or expensive experiments to a compiler tool.

### What counts as success?

* [Cai, Gomes and Scarlett, ICML 2021](https://proceedings.mlr.press/v139/cai21c.html)
  studied how to find a single acceptable action with a known threshold.
  They found that methods designed for this objective could reach it sooner
  than standard optimization on their experiments. [Rouyer, Ortner and
  Auer, ICML 2026](https://proceedings.mlr.press/v306/rouyer26a.html)
  analyzed how proximity to a threshold complicates decisions under noise.
  An exact Makoto result settles the comparison in one call. The CLI uses
  the threshold for stopping. Its candidate order is independent of the
  threshold, so a run can be evaluated against multiple budgets.
* [Wilson, NeurIPS 2024](https://proceedings.neurips.cc/paper_files/paper/2024/hash/b204de7078301292a8876a762eed3dcb-Abstract-Conference.html)
  studies stopping based on the probability of being within a tolerance of
  the optimum under a probabilistic model. That stronger question needs
  assumptions about unobserved values. Learn reports the measured output
  without attaching a confidence level or optimality gap.
* [Kinnunen et al., UAI 2026](https://proceedings.mlr.press/v337/kinnunen26a.html)
  prefer satisfactory inputs that remain acceptable under deployment
  perturbations. This matters for calibration. When small setting changes
  are expected, the objective can compute the worst cost over a specified
  neighborhood. The caller pays for the extra work inside that objective.
  A single nominal measurement only tests the requested setting.

### What should guide the next call?

* [Karantoumanis and Ploskas, Journal of Global Optimization 2025](https://link.springer.com/article/10.1007/s10898-025-01566-6)
  evaluated adaptive sampling added to derivative-free solvers on 594
  mixed-integer problems and GCC tuning. Their use of model error motivates
  reserving queries for regions poorly covered by observations. Learn uses
  normalized distance as a cheap measure of coverage. Large distance alone
  does not establish a prediction error.
* [Hvarfner, Hellsten and Nardi, ICML 2024](https://proceedings.mlr.press/v235/hvarfner24a.html)
  showed that scaling Gaussian process length scales with dimension can
  substantially improve high-dimensional optimization. [Papenmeier,
  Poloczek and Nardi, ICML 2025](https://proceedings.mlr.press/v267/papenmeier25a.html)
  linked failures to model initialization and found value in local search.
  [Tang, Kudva and Paulson, AISTATS 2026](https://proceedings.mlr.press/v300/tang26c.html)
  learn curvature in low-dimensional subspaces. Together these results
  argue for testing simple local models before fitting all interactions.
  Learn combines joint steps in shuffled groups of coordinates with
  one-dimensional models of each coordinate. It switches between them by
  their measured gain per call. A rotated cost surface tests whether
  these simple models capture enough of the interactions.
* [Malherbe and Vayatis, ICML 2017](https://proceedings.mlr.press/v70/malherbe17a.html)
  analyze sequential optimization under a Lipschitz condition, a bound on
  how quickly the objective changes with distance. [Almasi, Anahideh and
  Rosenberger, Computational Optimization and Applications 2026](https://link.springer.com/article/10.1007/s10589-026-00824-x)
  study how distance metrics affect estimated lower bounds and candidate
  selection with sparse observations. Learn uses a slope estimated on the
  current line to suggest a query. An unseen discontinuity can violate the
  estimate, so no interval is permanently discarded by that calculation.
* [Papalexopoulos et al., ICML 2022](https://proceedings.mlr.press/v162/papalexopoulos22a.html)
  use a piecewise-linear neural network and mixed-integer programming to
  solve constrained discrete acquisition problems. This can help when
  explicit constraints dominate search. Solving the model's acquisition
  problem exactly can still leave the true objective poorly understood.
  Learn supports independent bounds and explicit candidate pools, avoiding
  a solver invocation between cheap calls.

These papers inform the design. Their convergence and sample-complexity
results depend on their assumptions and algorithms. The measurements below
test the particular heuristic implemented in Makoto.

## How the search works

### Arbitrary-precision inputs and costs

If any numeric coordinate or the return type is `BigInt` or `BigUint`,
the [arbitrary-precision search](../crates/makoto-learn/src/minimize/big.rs)
keeps coordinates, costs and thresholds in their original units.
`BigInt` extends in both directions. `BigUint` starts at zero.
The [walkthrough](../examples/learn-minimize/README.md#search-beyond-128-bits)
shows how to supply bounds or leave an endpoint open.

The search starts each finite interval at its upper midpoint, each
one-sided interval at its finite endpoint and a fully open axis at zero.
It usually varies one coordinate through the best measured point. On
open domains, a stalled search also tries several coordinates together.
On open sides it probes nearby values and expands the search as it goes.
Line crossings and quadratic fits use integer arithmetic to suggest new
probes. With `--inputs`, the search instead ranks unused rows by nearest
measured cost and distance. Neither strategy guarantees a global minimum
within a finite budget. A flat slice can hide an improvement that needs
multiple coordinates to change together.

### Machine integers

1. The [command](../crates/kamotsu/src/commands/learn/minimize.rs) checks
   the package and the objective's executable closure. It maps each legal
   coordinate to an unsigned offset from its lower endpoint. For a signed
   output, the score is the exact offset from the return type's minimum.
   The caller sees the original signed values.
2. The [optimizer](../crates/makoto-learn/src/minimize.rs) tries the upper
   midpoint and the all-low and all-high corners. It never forms the product
   of the widths. Each call adds one input and its measured score to the
   model. The best input changes only on a strict improvement.
3. For one movable coordinate, search along a line through
   the best input. Use the last 64 observations and the incumbent, keeping
   only points whose other coordinates match. Test missing endpoints. For a gap of width `w`
   between measured costs `a` and `b`, imagine descending from both ends
   at the same estimated rate `k`. Their lines cross at a distance
   `(w - |a - b| / k) / 2` from the cheaper end. The optimizer scores the
   predicted improvement across gaps. It rounds the slope using integers
   or their reciprocals and can bisect a gap when the crossing gives no
   progress. A local parabola through three neighboring observations can
   also propose a step on smooth objectives. Periodically, or if the line
   runs out of proposals, rank eight candidates by predicted cost and
   distance from the same recent observations.
4. With two or more movable coordinates, the block fit [shuffles them into groups](../crates/makoto-learn/src/minimize/block.rs)
   of up to eight on the first pass and four thereafter. Probe each
   coordinate once from the same measured point, even if a probe wins.
   Estimate a slope along each axis relative to its span. Try moving
   the entire group downhill, then use the measured cost and the initial
   slope to fit a quadratic along that direction. A nearly linear response
   suggests trying the corresponding bounds. A flat or repeated proposal
   ends the group and triggers a broad sample. Pinned axes stay fixed.

   Each thread can reuse initial shuffles for fully movable boxes with
   the original generator seed and exactly three observations. Up to
   1,024 coordinates, keep the twelve most recently used sizes. Move a
   hit to the front and replace the least recently used size on a miss. Sizes
   1,025 through 2,048 share a separate slot. The stored permutations use
   at most 28 KiB of 16-bit axis indices per thread. Check the full
   length before reuse and advance the generator by the same D − 1
   draws. On a cache miss, rebuild from a shared 16 KiB table of initial
   draws, reducing each draw modulo its current shuffle size. For other
   boxes and later passes, shuffle directly.

   For equal positive spans and at least eight axes, leave the axis
   buffer empty until the first shuffle. On a hit, copy the saved
   order directly. When a shuffle is needed, fill in the original
   order first. This includes a search where a duplicate corner has
   already advanced the generator.

   Probes normally start at 1/20 of each span. If the first group's
   largest change times the number of movable coordinates is at most
   half the largest cost difference to a corner, a longer move may help.
   During the first two passes, use 1/3 of the span as the base distance
   when neither of the last two trials improved the incumbent. Disable
   widening once a group improves the cost by more than three times its
   largest single-coordinate change. An exact tie between a probe and
   its starting point takes precedence. From the next group on, use 1/8
   of the span and spend two passes at each scale. Both probe distances
   and joint step sizes halve each scale and reset after eight scales.
   These choices reuse the same measurements and have no separate budget.

   With at least 32 movable coordinates, the search can use other
   strategies. It compares the largest initial probe response times
   the number of movable axes to the largest corner response. Both
   responses are absolute differences from the first group's starting
   cost. The denominator is at least one. The following thresholds are
   empirical. The solver uses no function names, optima or future
   budgets.

   * When the midpoint wins and all eight probe costs rise by similar
     amounts, a coarse step may have overshot a useful slope. Require
     the smallest rise to be at least half the largest, with some
     variation. If a joint step fails within the first 63 calls, the
     midpoint is still best and there are no ties with the anchor,
     estimate the full direction there. Each movable axis gets one
     downward probe of its span divided by 2²⁷, rounded down to at
     least one unit. Normalize the slopes by the largest magnitude.
     Search up to a quarter span along the downhill direction, trying
     fractions 1/2, 1/4, 3/4, 1/8 and so on. A repeated point, zero
     slope vector or 256 line trials ends this search.
   * If both corners cost nearly the same, changing the other axes
     can reveal a useful direction. This requires at least 128 movable
     axes, a winning midpoint among the three initial points, a response
     ratio at most 16 and some improvement on an initial probe. The
     corner difference must be at most 1/16 of the larger corner
     response. The mean absolute probe response times the movable axis
     count must be at least 3/8 of that larger response. Keep a first
     group that improves by more than four times its largest probe
     response. Otherwise make one balanced pass in groups of up to
     127 axes. Probe at ±45% of the span around the midpoint, holding
     unvisited groups at the better corner. Apply the fitted step at
     the group's original incumbent. Use a nominal eighth of a span,
     blending 80% of the contrast sign with 20% of its normalized
     magnitude. Refine in groups of eight with probes of 1/10,000
     span and a joint root mean square step starting at 0.006 span.

   The remaining alternatives require a failed downhill trial within
   the first 63 evaluations and no exact ties with the anchor.

   * For a response ratio from 1/16 through 1.5, if both joint trials
     fail, try a group of up to 63 axes together. This requires at least
     six of the first eight slope magnitudes to be at least 1/32 of the
     largest. A Walsh–Hadamard matrix supplies balanced directions, with
     one column per axis and the constant column omitted. Each row costs
     one evaluation. The number of rows is the smallest power of two
     greater than the group size. Use the measured cost contrasts to try
     one joint move toward lower cost. The initial probe distance is a
     quarter span and the joint move has a nominal root mean square of
     one eighth of the normalized span. Both shrink by a factor of four
     each pass and reset after eight passes. If the first group makes no
     improvement, resume the local search.
   * Above a ratio of 16, if the group's gain is no larger than the
     biggest probe response, take single-coordinate steps from the latest
     winner. Start at half a span. The interval between halvings is
     one third of the movable axis count rounded down, clamped to
     16–96 evaluations and counted from the start of the run.
     For intervals shorter than 96 calls, halve up to twelve times.
     The region search in step 5 decides when to leave these steps.
   * At the 96-call limit, keep the coordinate search and normally
     halve up to ten times. Compare the cost range on calls 14–48
     with the largest initial probe response. If the range exceeds
     four times that response and at least one of those calls costs
     more than the midpoint, shrink continuously between successive
     halvings. Use two thirds of the movable axis count rounded down,
     capped at 512 calls per halving, ending at 1/4,096 of a span.

   With at least 288 movable axes, Learn also checks the local fit or
   coordinate search after 64 calls. Let D be the movable axis count
   and P the largest absolute change on calls 4–11 from the best of
   the first three costs. Consider a joint search if D × P exceeds
   eight times the range of those first three costs, neither joint
   trial on calls 12–13 improved that starting cost by more than 8P,
   and the range on calls 14–64 exceeds 4P. Start after 64 calls.
   If even the worst cost on calls 14–64 beats the midpoint by more
   than a third of that window's range, allow the existing search
   through call 384. Shorten that wait to 256 when D exceeds 384 and
   the initial joint trials gained at most 2P. When no switch is
   pending or active at call 256, reconsider the local or coordinate
   search with the same thresholds on the wider window of calls
   14–256. Require strict improvements to the running minimum on at
   least 4% of those calls before switching, with one exception.

   Above 512 movable axes, a weak joint fit can precede a stall.
   When the record count falls short, require the midpoint to be a
   best initial point and the joint gain to be at most P/2. Relative
   to that midpoint, calls 14–256 must include both an improvement
   above 2P and a setback above 4P. If calls 193–256 set no record,
   start halfway to the winner. Use a 32-batch cycle with radius
   and step coefficients 0.04 and 0.14.

   For 288–384 movable axes, check for infrequent progress at call 128
   if no switch is active or pending. Retain the D × P and 8P joint-gain
   tests. On calls 14–64 and again on 65–128 require two new lows
   at least eight calls apart and a cost more than P above the best of
   the first three. Count records over the entire search. Allow at
   most five new lows across the two windows. If the best cost has
   fallen by more than P from that initial reference, start the next
   batch around the best measured input. This rule does not require
   a range above 4P.

   At that same review, a joint gain above 2P and at most 8P can
   justify a switch even when the two windows lacked repeated
   improvements. Require the D × P test, a range at most 4P on
   calls 14–64, a range above 4P on calls 14–128 and a setback
   above P from the best of the first three
   costs on calls 65–128. With at most one measurement below the
   best through call 64, probe around the winner with a 16-batch
   cycle and coefficients 0.035 and 0.12 unless the previous rule
   applies. If several beat the old low but only one sets a new
   record, require call 64 to match the first window's best. Start
   halfway from the midpoint to the winner with a 16-batch cycle
   and coefficients 0.045 and 0.14. This catches
   [a stall after a productive window](../examples/learn-minimize/scaling/bend8/README.md#why-20670-stalled).

   On those same dimensions, check again at 192 if no switch is
   active or pending. Let S be the range of the first three costs.
   If the initial joint trials gained more than zero but at most P,
   look for an improvement above 2P but below S by call 128, measured
   from the best of the first three. Require fewer than 4% new lows
   on calls 129–192 and a range above 4P on calls 14–192. Keep the
   D × P test. Start halfway between the midpoint and the best input
   at call 192, with a 16-batch sign cycle, radius coefficient 0.035
   and step coefficient 0.12.

   For D above 512, an initial gain above 8P can still lead to a
   switch at call 65. Keep the spread and range checks. Require that
   no point on calls 33–64 beats the best on calls 1–32 and at least
   one costs as much as the best of the first three or more. This
   catches a large early gain followed by a stall.

   If this stall check fails above 512 dimensions and the joint
   gain exceeds 8P but is at most S/2, check calls 14–64 for both
   a gain above S/2 and a setback of more than P relative to the
   best of the first three. Keep the same spread and range tests.
   Wait eight more calls, then start halfway from the midpoint to
   the best input measured through call 72. Use the same directions,
   step and decay as the 192-call switch.

   Two other patterns favor starting from the **best measured input**.
   Keep the D × P test and require the cost range from call 14 through
   the review to exceed 4P in both cases.

   * At 64 calls, if the joint gain exceeds both 8P and half the initial
     three-point spread, look for a point after call 13 beating both
     joint trials. Give the stall rule above priority.
   * With D above 512 and no pending switch, recheck a joint gain in
     (P/2, P] after 96 calls, or one in (P, 8P] after 128. The midpoint
     must be at least as good as either corner. Require a cost exceeding
     the midpoint cost by more than P/2 both on calls 14–64 and on
     calls 65 through the review.

   With D above 512, a better corner can also justify a switch at
   call 128 if none is pending or active. Keep the D × P test and
   require a range above 4P on calls 14–128. A corner must beat the
   midpoint. The best probe on calls 4–11 must beat both corners
   and both joint trials. It must gain P from the better corner,
   so no other probe moves the cost more in the opposite direction.
   On calls 14–64, require that no cost beats that probe and at least
   one exceeds the midpoint cost. Require a new low on calls 65–128.
   Start halfway between the box midpoint and the best measured input.
   Use a 64-batch sign cycle, radius coefficient 0.035 and step
   coefficient 0.14.

   The same halfway start at call 129 can help after a
   [productive joint step from a corner](../examples/learn-minimize/scaling/ridge6/README.md#why-20776-stalled).
   Keep the dimension, corner, D × P and overall range tests above.
   Require a joint gain above P and at most 8P, and a range at most
   4P on calls 14–64. Calls 65–128 must beat the low on calls 14–64
   and include at least two costs more than 4P above the better
   corner. A single outlier leaves this search alone.

   [A corner can also hide variation](../examples/learn-minimize/scaling/trough7/README.md#why-20445-stalled).
   Above 512 movable axes, keep the D × P test and consider a range
   at most 4P on calls 14–64. Require the better corner to beat the
   midpoint and every trial on calls 4–13. If the later window has
   both a gain and a setback larger than P relative to that corner,
   start probing from the midpoint at call 65. Use the balanced
   16-batch cycle with coefficients 0.045 and 0.14.

   One exceptionally good axis can make 4P too large. At call 64
   only, if the range on calls 14–64 is at most 4P, keep the D × P
   test but also check the second-largest absolute response Q on
   calls 4–11. Require P > 2Q, Q > 0 and a range exceeding 4Q. The
   midpoint must be at least as good as either corner. The probe
   gaining P must still beat every measurement on calls 12–64,
   and some cost on calls 14–64 must exceed the midpoint cost.
   Start the balanced search at the winning probe.

   Above 512 movable axes, review a pending 384-call switch at call
   256. Look for at least four new lows on calls 65–128 and at least
   two more on calls 129–192 with a total gain below P in this latter
   window. If calls 193–256 then set no record, start the joint search
   immediately halfway to the best input from the box midpoint. Use
   a 64-batch cycle with radius and step coefficients 0.04 and 0.12.

   Above 512 movable axes, review the record counts and total gains
   in successive 64-call windows once at the start of joint search.
   A record strictly improves the lowest cost seen so far. The
   [first study](../examples/learn-minimize/scaling/range14/README.md)
   and [follow-up](../examples/learn-minimize/scaling/horizon5/README.md)
   give examples of the following decisions, in priority order.

   * At 256, only review a balanced start at the midpoint. Suppose
     window two sets at least four records and window three sets at
     least as many with a smaller total gain. If window four sets no
     records, start halfway to the winner from the midpoint. Use a
     64-batch cycle with coefficients 0.035 and 0.14.
   * Otherwise at 256, four or
     more records in each window but a total gain below 4P favor a
     32-batch cycle with coefficients 0.045 and 0.14. Otherwise,
     if the initial joint gain exceeds P, the second window gains
     more than zero but less than half of P (rounded down), the
     third sets at least four records and the fourth gains more
     than 2P, use 0.035 and 0.12 over 32 batches. Keep the original
     schedule if the smaller radius would round to zero on every
     axis by the second batch.
   * At 384, check for exactly one record in window two and at least
     four in each of windows four, five and six. Start at the midpoint.
     If window three also set at least four records, use a 64-batch
     cycle with coefficients 0.05 and 0.15. Otherwise use a 16-batch
     cycle with coefficients 0.045 and 0.14.
   * At 384, if windows two and four each set at least four records,
     look for a decline to at least two but fewer records in window
     five, then none in window six. Require one of windows four and
     five to gain less than P/2 and the other more than P. Start
     halfway to the winner. If the larger gain came last, use
     coefficients 0.04 and 0.12 over 64 batches. If it came first,
     refresh signs every 16 batches with 0.045 and 0.14.
   * Otherwise at 384, if window six sets more records than window five,
     check for either of two patterns. Windows two and three set
     no records, windows three and four together gain less than P,
     and window six sets at least four records. Or window four gains
     more than 2P and window six gains less than window five. In
     either case start halfway between the midpoint and the winner
     with a 32-batch cycle and radius coefficient 0.045. Use step
     coefficient 0.14 if the first pattern has a record in window
     four, and 0.125 otherwise.
   * If window two sets fewer than four records, window three sets
     none, window four sets at least four, window five gains at
     least 2P and window six sets fewer than four records, start at
     the winner with coefficients 0.035 and 0.125 over 16 batches.

   For the remaining cases start at the midpoint by default. After 256 calls
   with at most 384 movable axes, start halfway from the midpoint
   to the best point measured so far. Also use this halfway start
   after 384 calls when D exceeds 512 and a productive sweep has
   slowed, subject to the following priority rule. If calls 193–256
   and 257–320 each decreased the running minimum by more than P
   and calls 321–384 set no record, move three quarters of the way
   to the winner with a 32-batch sign cycle and coefficients 0.035
   and 0.12. This takes precedence over the halfway start.

   For the halfway start after 384 calls, require at least four
   strict improvements to the running
   minimum on calls 129–192. The gain over calls 129–256 must exceed
   both 2P and the gain over calls 257–384. If calls 257–320 and
   321–384 each set exactly one record and the latter gained more,
   retain three quarters of the displacement instead of half. Keep
   the same probe radius, step and cycle.

   If that slowdown test fails with D above 512, compare consecutive
   64-call windows. Count only new lows over the whole search. Measure
   each window's gain by the decrease in the running minimum.

   * Start halfway if the gain on calls 193–256 was smaller than on
     calls 129–192, calls 257–320 set at least two records, and calls
     321–384 set fewer records than calls 257–320.
   * Otherwise, if calls 65–128 set fewer than four records and calls
     257–320 gained at least 2P, start three quarters of the way to the
     winner. Compute this with two successive integer midpoints.
     If calls 257–320 set at least eight records and calls 321–384
     set even more, retain only half of the displacement.
   * Otherwise, check for a gain above 4P on calls 65–128 followed
     by gains below 2P on both 129–256 and 257–384. If each of
     the final two 64-call windows set at least four records,
     retain three quarters of the displacement and use coefficients
     0.04 and 0.14 over a 32-batch cycle.
   * If each of the final two windows set just one record, check that
     gains fell from calls 129–192 to 193–256. When the gain over
     129–256 exceeds both 2P and the gain over 257–384, start three
     quarters of the way to the winner with a 64-batch sign cycle and
     coefficients 0.04 and 0.12.
   * If none of those checks matched, also consider a later slowdown.
     Require at least four records on calls 193–256, none on calls
     321–384 and a gain on calls 129–256 exceeding both 2P and the
     gain on calls 257–384. Start three quarters of the way to the
     winner with a smaller probe radius.
   * Use that same smaller radius and three-quarter start after two
     bursts of progress. Require no record on calls 129–192, at least
     four on 193–256, fewer than four on 257–320 and at least four on
     321–384.
   * Next, look for at least four records in each of
     calls 65–128 and 193–256. Require a gain above P in 193–256,
     but at most 2P in each of 129–256 and 257–384. Start three
     quarters of the way to the winner with a 64-batch sign cycle
     and radius coefficient 0.04. Use step coefficient 0.125 if
     calls 257–320 gained more than P, 0.15 if the last window
     gained more than the preceding one, and 0.14 otherwise.
   * If none matched, consider a slowdown after a gain above 2P
     with at least four new records on 193–256. Require the gain
     over 257–384 to exceed P/2 but fall below that over 129–256,
     and the last 64 calls to gain less than P. Move three quarters
     of the way to the winner. Use coefficients 0.035 and 0.12 over
     32 batches, except after one record in the final 64 calls,
     when the coefficients are 0.04 and 0.14 over 64 batches.
   * Finally, if calls 129–192 and 321–384 each saw at least two
     records but gains on 129–256 and 257–384 were below 2P and P
     respectively, use the same three-quarter start with the
     32-batch settings.

   If the 384-call review above 512 axes leaves the starting point
   at the midpoint, two patterns still favor balanced signs. After
   no record on calls 129–192, require gains at most P/2 on 129–256 and
   below 2P on 257–384, with at least four records in the last 128
   calls. Use a 32-batch cycle with coefficients 0.04 and 0.14.
   If every 64-call window after the first set at least four records,
   use a 64-batch cycle with coefficients 0.05 and 0.125.

   Assign each movable axis to one of 15 nonconstant Walsh columns and a sign.
   Measure 16 points, moving each axis eight times in each direction
   before rounding and clipping. Cache both offsets and the sign
   pattern for each axis. Sum the two possible contributions to the
   visited index by column. A butterfly calculation forms the 16 keys
   from the all-positive sum and the difference for each sign change,
   using wrapping integer arithmetic. Axes with the same
   span and column can also share the rounded step magnitude.
   When every span is equal and fits in a `u64`, the probe offsets
   use saturating word arithmetic before clipping to the span.
   For spans below 2⁴⁸ and D ≤ 2¹⁵, check that twice the rounded
   step times D² fits in a word. The odd weights in the visited key
   sum to D², so this bounds the total decrease from the key with all
   axes high. Accumulate that key at full width and the decreases per
   signed column in single words. When centered at the original
   midpoint, compute the two shared offsets once. Multiply the high
   offset by D² for the baseline key. For each signed column, sum
   its odd weights and multiply by the difference between the offsets.
   Store the 16 sign bits below the
   upper offset in one word and keep the lower offset in another.
   Select eight packed pairs at a time. Capture the row mask by
   value so the selection loop can keep it in a register.
   For other word spans store the upper offset and the bitwise XOR
   of the offsets, reading the signs separately. Select eight pairs
   at a time in that case. Both loops handle remaining axes individually.
   A 16 KiB table generated at compile time holds the initial random
   column choices. When the requested group fits, advance the stream
   by the corresponding draw count. Otherwise generate the whole
   group directly. Both paths give the same coordinates and state.
   Use signed word offsets for the fitted center only when every rounded
   magnitude is strictly less than 2⁶³. Compute both signs once per
   column so each axis can look up its signed step directly. On a
   uniform span M ≤ 2⁶² − 1, first clip each signed step to [−M, M].
   A larger step would land at the same boundary. Add the step to
   each coordinate and clip to [0, M]. The sum lies in [−M, 2M]
   and fits in a signed word. For larger word spans, flip bit 63
   to map the unsigned coordinate and span into signed order, add with
   saturation, clip to the translated span and flip back. For larger
   steps or unequal spans, shift each coordinate separately. Where
   its span fits in a nonnegative signed 64-bit integer, saturating a
   rounded step to the signed range already reaches the same clipped
   endpoint. Use full-width arithmetic for larger spans. The inputs,
   costs and visited keys remain `u128`.
   Use the cost contrasts to propose a new center. Continue from it
   even when it loses. Keep the best measurement over all searches.
   With b completed batches, set `t = 17b/D`.

   * For ordinary starts after 64 or 384 calls, draw new signed columns each
     batch. Divide the probe radius of 0.035 span and root mean square
     step of `0.09 × sqrt(16/D)` span by `1 + 2t`.
   * For an ordinary start after 256 calls, spread the shuffled axes evenly
     across the columns. Within each column, vary the relative signs
     using a second Walsh pattern over 16 batches. Draw new random
     signs for each cycle. Divide the radius of 0.045 span and step
     of `0.14 × sqrt(16/D)` span by `1 + 4t + 4 × max(0, t − 1)`.
     When a flat fourth window advances a scheduled 384-call switch,
     use the same decay with coefficients 0.04 and 0.12 and a 64-batch
     cycle. Use the ordinary 16-batch settings after the strong initial
     gain and stall.
     For a slowing sweep at 384, extend the sign cycle to 64 batches
     to distinguish up to 64 axes within each column.
   * For falling record counts or renewed gains after 384 calls, use the
     balanced schedule and decay above with radius numerator 0.05
     and step numerator `0.125 × sqrt(16/D)`. Use 32 batches per cycle
     for falling record counts and 64 for renewed gains.
     For the later slowdown or the two bursts after a flat window,
     use 32 batches per cycle with radius numerator 0.035 and step
     numerator `0.12 × sqrt(16/D)`.
   * When starting at the best measured input, use balanced signs over
     16 batches with the same decay. The radius and step coefficients
     are 0.015 and 0.09 through 512 axes and 0.05 and 0.14 above that.
     For the infrequent progress rule at 128 calls, use 0.05 and 0.12.
     For the isolated axis gain with range at most 4P, use 0.035
     and 0.12 at either size.
     The step coefficient multiplies `sqrt(16/D)`.

   Normally measure each center. For a start after 64 calls, if the
   best first-batch probe beats the midpoint but loses to the prior
   winner, use the first center only to generate probes. Spend the
   saved call on a provisional step by call 128. Subtract the mean
   of the first 13 costs in the fourth batch and give the three unseen
   rows zero weight. The provisional step can win. Its cost stays out
   of the full 16-row fit that sets the next center.

   For an ordinary start after 64 calls above 512 movable axes, check
   for a corner that beat the midpoint and a later winner from calls
   14–64. If all 16 first probes lost to the midpoint and one to three
   beat the measured fit, start batch two halfway from the midpoint
   to that winner. Retain the batch count and use balanced signs over
   16 batches, the 256-call decay and coefficients 0.035 and 0.12.

   For an ordinary start after 64 calls above 512 dimensions, keep
   a winning fourth-batch preview at call 128 if both the second
   and third measured centers improved on the pre-switch winner,
   the third beat the second, and both lost to the best probe of
   batch two. All third-batch probes must lose to the second center.
   Require the full fourth center to beat the second probe winner.
   At call 133, start from the preview with balanced signs and
   coefficients 0.04 and 0.12 over 16 batches. Retain the batch
   count. If the partial fit was flat and skipped the preview, an
   ordinary probe at call 128 cannot trigger this change.

   For an ordinary start at call 65 above 512 movable axes, check
   whether the best cost through call 64 was first reached on calls
   57–64. The first two batches must both lose to this winner, with
   the same number of probes beating the midpoint in each batch,
   either zero or one. Require the second fitted center to beat the
   midpoint and all 32 probes. The third center must beat the second
   and its own probes. Wait until three full fitted centers have
   been measured. If the first was provisional, require a measured
   preview and a fourth full center that beat the third. Skip this
   check when the second center was deferred. Start the next batch
   around the best measurement so far, retaining the batch count.
   Use balanced signs over 64 batches, coefficients 0.035 and 0.14,
   and the decay of the 256-call switch.

   For starts other than the 256-call switch, check the first two batches of
   probes. If all 32 cost more than the best point before the switch
   and fewer probes beat the midpoint in the second batch, use the
   second center without measuring it. This advances later trials by
   one call, including the provisional step when present. Spend the
   saved call after the last complete batch that fits within the
   smallest power of two at least D, counting from the start of the
   entire search. Try the coordinate-wise midpoint of the latest center
   and the one four batches earlier. Skip it if already measured.
   Resume the same sequence from the latest center. The extra trial
   can win or stop the run, and stays out of every batch fit.

   Above 512 axes, review an ordinary delayed start at call 385
   after two complete random batches. Require a winner from calls
   369–384 that still leads, and at most eight first probes beating
   the midpoint. If both centers improved in turn from the midpoint
   but the second gained less than the integer part of one eighth
   of the winner’s gain, start halfway from the midpoint to that
   winner. Use coefficients 0.045 and 0.14 over 16 batches.

   After an ordinary delayed start at call 385 with more than 384 movable axes,
   check the first three centers if all three were measured and the
   best point still predates the switch. If the second center costs
   strictly less than both neighbors, start the fourth batch there.
   Use the balanced columns, step and decay of the 256-call switch
   with the original radius numerator of 0.035. Keep the batch count
   and draw fresh signs for the remainder of the cycle. Returning to
   a measured center costs no extra call.

   Above 512 axes, the same three measured batches can also reveal a
   reversal in the best probes while the fits keep improving. Require
   the pre-switch winner to lead and the second probe winner to beat
   the third. In ascending cost order the next points must be the third
   fit, first probe winner, second fit and first fit, with no ties.
   Keep the third fit and switch to balanced signs over 16 batches
   with coefficients 0.045 and 0.14.

   Above 512 axes, check any delayed start after four measured batches
   if the pre-switch winner still leads. Require one to three probes
   in the first batch to beat the initial midpoint and a strictly
   better probe winner in each of the next two batches. If the fourth
   center improved on the third while the best probe got worse, keep
   the fourth center only if it beat all its probes. Otherwise return
   to the measured winner. For this change use balanced columns, a
   64-batch cycle, the 256-call decay and coefficients 0.05 and 0.14.

   Also check for broader support when the directions are still random
   and the same pre-switch winner leads. At least eight first probes must
   beat the midpoint. Require both the count and the best probe to
   improve strictly in batches two and three. If the best probe or the
   fit then gets worse in batch four, apply the same center choice and
   64-batch cycle with coefficients 0.04 and 0.12.

   For a 32-batch sign cycle, check a delayed search after six measured
   batches if the pre-switch winner still leads. Require six strictly
   improving centers. If the fifth fit lost to its probes, the sixth
   won and the best probe got worse, keep the sixth center. Draw fresh
   signs and narrow the probe radius to coefficient 0.035 with step
   coefficient 0.125 and a 32-batch cycle.

   Above 512 axes, check again after eight full batches when the
   local winner still leads and no fit was deferred. Require three
   strictly improving probe winners, each beating its fitted center.
   The second must fall short of recovering half the local gain from
   the box midpoint. The third must exceed that halfway mark. If both
   the seventh and eighth fits beat their own probes, keep the eighth
   center and draw new balanced signs. Use a 64-batch cycle with
   coefficients 0.04 and 0.14.

   Above 512 axes, review delayed starts after `ceil(D/64)` complete
   batches, about a quarter probe per axis. Include random directions
   and 16-batch cycles only, with no deferred center. If calls 129–192
   set no records and each of the latest two fitted centers set a
   record, keep the latest center. Use balanced signs over 64 batches,
   the 256-call decay and coefficients 0.035 and 0.09.

   Above 512 axes, review these delayed starts again after
   `ceil(D/32)` batches, about half a probe per axis. Include a search
   that returned to the second center. Exclude starts with long sign
   cycles or a deferred center. Require the current winner to come
   from the joint search. Check for a burst of progress followed by a
   reversal in its first eight batches. None of the first six may
   beat the local winner. Batch seven must improve on the best of
   those six by more than one eighth of the local gain from the
   midpoint. Batch eight must lose to batch seven.

   If the running minimum fell by less than half as much over the last
   four batches as over the preceding four, regroup now. Keep the
   latest center, use balanced signs over 16 batches and the 256-call
   decay with coefficients 0.04 and 0.12. Otherwise allow four more
   batches before regrouping with a 64-batch cycle. Use coefficients
   0.06 and 0.15 if the latest center won, or 0.04 and 0.10 otherwise.

   With more than 512 movable axes and an ordinary start at call 65,
   check whether the measured second center lost to its best probe.
   Two patterns warrant a switch to balanced columns at this point.
   Both use the 256-call decay and radius numerator 0.035.

   * If every trial since the switch lost to the initial midpoint,
     return to the measured winner. Use a 64-batch sign cycle and
     step coefficient 0.14.
   * If exactly two of the 32 probes beat the midpoint, require a new
     record in the second batch and a second center better than the
     midpoint. When both centers were measured, move halfway from the
     second center to the winner. If the first was provisional, keep
     the second. Use a 32-batch cycle and step coefficient 0.125.

   If directions are still random after three batches, check for
   disagreement between the probes and the fit. Require a strictly
   lower best probe cost in each of the first three batches. The
   second and third centers must have been measured. The third center
   must lose to the best probe in its own batch.

   If the second center fails to beat the pre-switch winner, check
   whether each of the first three batches improved on the midpoint
   with at most four such probes in the second batch. Require the
   third batch's best probe to beat the pre-switch winner while
   gaining less than half the range on calls 14–64 from the midpoint.
   Finish any pending provisional step and its batch. Regroup halfway
   between the latest measured center and the incumbent. Use balanced
   columns, a 16-batch sign cycle, the 256-call decay, radius numerator
   0.035 and step numerator `0.12 × sqrt(16/D)`.

   If the second center beats the pre-switch winner, apply a different
   check for reversal. The third must lose to the
   second center, the best measurement before that center and the
   best probe in its own batch. Also require the third center to
   retain less than half the cost reduction from the initial midpoint
   to the better of the second center and the best third-batch probe.
   If all conditions hold, finish the batch containing call 256.
   Start batch 13 at the latest center with balanced columns and
   fresh signs. Use the 256-call decay,
   radius numerator 0.035 and step numerator `0.12 × sqrt(16/D)`.
   Batch 13 starts at call 269 when all centers are measured or
   the provisional evaluation uses the saved call. A zero provisional
   direction can bring it forward by one call.

   At the end of batch four, if directions are still random, check
   for a weak start. Require one to three probes in the first batch
   beating the midpoint and a third center that lost to its own
   best probe. If both initial centers were skipped and the pre-switch
   winner still leads, check for an improving best probe in batch two.
   If the third center beat the second probe winner and the fourth
   center lost to the third, start halfway between the fourth center
   and the incumbent. Keep the scheduled blend and use the balanced
   settings of batch 13.

   If the best probe got worse in batch two, check the following.

   * If both initial centers were skipped, every second-batch probe
     must cost more than the midpoint. If the pre-switch winner still
     leads, use the balanced 256-call settings with coefficients 0.045
     and 0.14. If the third fit beat the first batch's best probe and
     the fourth fit set a record, use a 32-batch cycle with coefficients
     0.035 and 0.125. Both keep the latest center and pending blend.
   * With a measured second center, it must lose to its own best
     probe and to the third center. If the first center was skipped,
     require a still worse third probe winner and no new incumbent.
     Start halfway between the fourth center and the incumbent.
     If the first center was measured, require the second center
     to lose to the first and the fourth to set a record. Keep that
     fourth center. Both paths use the balanced settings of batch 13.

   For a random start after 64 calls above 512 axes, check after
   `ceil(D/64)` batches if all fitted centers were measured. Exactly
   one first-batch probe must have beaten the midpoint. It must also
   have beaten the pre-switch winner and every second-batch probe.
   If both latest fits set records, keep the latest center and use
   balanced signs with coefficients 0.04 and 0.12 over 64 batches.

   If the first center was provisional and the next two were measured,
   also check for these patterns while directions are still random.
   Keep the latest center and use the same balanced settings as batch 13
   unless a different cycle is given.

   * After six batches, the pre-switch winner still stands. The second
     center beat all three initial probe winners, then the third center
     lost to all three.
   * After eight full batches including the extra preview, require
     a new record at the eighth center. One to three first probes beat
     the midpoint. The best probe improved in batch two, then got worse
     in batch three as fewer probes beat the midpoint. The second fit
     beat its own probes but lost to the local winner. The third fit
     beat that winner. Use 32 batches with coefficients 0.035 and 0.125.
   * After `ceil(D/32)` batches, require fewer than four first-batch
     probes to have beaten the midpoint. The second center must have
     beaten the midpoint and the third must have beaten the second.
     If the gain on the initial joint trials was at most P, regroup
     only if the four latest measured centers show three consecutive
     strict cost increases. A tie breaks that sequence.
   * At the same review, with the same early probe and center checks
     and an initial joint gain above P, look for either of two patterns.
     In the first, the second probe winner lost to the first, fewer
     than eight third-batch probes beat the midpoint and the third
     center lost to the pre-switch winner. In the second, the third
     probe winner lost to the second after more than eight second-batch
     probes beat the midpoint.

   Four batches after the half-probe review, reconsider a provisional
   start with random directions and an initial joint gain above P.
   Require a record at the latest center, fewer than eight first probes
   beating the midpoint and at least as many such probes in the third
   batch as in the second. Both the second and third centers must beat
   the midpoint. Keep the new record and use the balanced decay if
   either condition holds.

   * Just one first probe beat the midpoint and the third fit set a
     record. Use coefficients 0.03 and 0.12 over 16 batches.
   * The second fit retained less than half the gain of its best
     probe. The third batch had a worse best probe and its center
     lost to the first probe winner. Use coefficients 0.04 and 0.125
     over 64 batches.

   For starts at 64 with more than 512 movable axes, check completed
   batches that still use random directions after the earlier reviews.
   Count support as the number of probes that beat the box midpoint.
   Compare a fit to the best probe in its batch separately. These
   checks spend no calls and keep the current batch number for decay.

   * When the midpoint is at least as good as both corners and
     both joint trials lost to all three anchors, check the first
     measured fit. If it beat every probe but lost to the midpoint,
     return to a winner from calls 49–64. Use coefficients 0.035
     and 0.12 over 16 batches.
   * After a provisional first fit, check for at least two supporting
     first probes and more than twice that many supporting second
     probes, still fewer than eight. The first probe winner must
     retain less than half the local winner’s gain. If the second
     center beat every second probe but lost to the first probe
     winner, return to the leading local winner. Use coefficients
     0.04 and 0.12 over 64 batches.
   * If the preview at call 128 still leads after the fourth fit,
     check for a provisional first fit and this strict order from
     best to worst cost. The fourth fit beats the second fit, which
     beats the local winner, followed by the third fit and the
     second and third probe winners. Start halfway from the preview
     to the fourth fit with coefficients 0.04 and 0.12 over 64 batches.
   * If all first probes lost to the midpoint but the first fit beat
     it, compare the gain to the local winner's gain. If the fit
     retained less than half and the winner came on call 64,
     start halfway from the first fit to that winner with 0.035
     and 0.12 over 16 batches. For winners from calls 49–63,
     require the initial joint gain to exceed P and the first fit
     to beat both initial joint trials. Return to the winner
     with coefficients 0.05 and 0.125 over 64 batches.
   * After two measured fits, consider a first batch entirely worse
     than the midpoint, fewer than 16 improvements on the midpoint
     in calls 14–64, and at most four supporting second probes. The
     second probes must beat the previous local best and their fit
     must beat the midpoint. Keep a record fit with coefficients
     0.035 and 0.12 over 16 batches. If the fit lost to its probes
     and at least three supported it, start halfway back to the
     winner with 0.045 and 0.14 over 64 batches.
   * If all 48 probes in the first three batches and the first
     fit lost to the midpoint but the next two fits set records,
     revisit after six complete batches. If the sixth fit lost
     to the fifth, return to the best measured input with 0.04
     and 0.12 over 64 batches.
   * After a skipped first fit, check for weak support and a fourth
     fit worse than both its partial estimate and the third fit.
     If the sixth fit approaches the local best from above, use
     0.045 and 0.14 over 64 batches. The check accounts for a
     skipped second fit when locating the preview.
   * With a skipped first fit and a measured second fit, a single
     supporting first probe can precede a record in batch two. If the
     preview at call 128 strictly beat every other point through batch
     four and the sixth fit lost to the fourth, start halfway from the
     sixth fit to the winner with 0.04 and 0.12 over 64 batches.
   * With the same fit schedule, suppose the second probe winner
     improves on the first but still loses to the local winner. If
     both batches have equal support of one or two, check the third.
     If the best probe got worse and the second fit beat the midpoint
     but the third lost to it, keep the third fit and use 0.04 and
     0.14 over 32 batches. Still take the preview at call 128. If the
     fit in batch two beat its own probes and the next fit got worse,
     a record fit at batch 12 can instead start a 64-batch cycle with
     0.04 and 0.12.
   * With a skipped first fit and a measured second, check for
     fewer than four supporting first probes and strictly increasing
     support through batch three. Suppose a second probe beat the
     local winner, the second fit lost to it, and the third fit
     beat it. If the third probe winner improved, still beat its fit
     and had at most four supporting probes, keep the fit with
     0.035 and 0.14 over 64 batches. If the third fit fell between
     the second probe winner and a worse third probe winner, use
     0.045 and 0.14 over 16 batches. Retain the preview at call 128.
   * With the same fit schedule, if both first batches had equal
     support of one or two and the second probe winner was worse,
     require the second fit to beat the local winner. The third
     fit must beat the second fit and all its own probes, then the
     preview and full fourth fit must each improve on the preceding
     fit. Keep a record fourth fit with 0.04 and 0.12 over 64 batches.
   * If at least eight first probes supported the move, the second
     probe winner improved but still lost to the local winner, and
     the best probes then worsened twice, count the preview among
     the fourth probes. Also require strictly improving fits from
     batch two through four. If the fit at batch 15 is still the winner
     after batch 16, keep the latest fit with 0.04 and 0.14 over
     32 batches. This also requires skipping only the first fit.
   * If the second fit was measured and the best probe improved in
     each of the first three batches, look for confirmation in the
     fourth fit or a sparse start followed by a stall or a record
     at the 12th or 16th batch. The exact support and ordering checks
     are in `Projection::review_early`. Use 0.04 and 0.12 over 64
     batches when confirmed.

   When converting nonnegative step sizes to integer offsets, use a
   64-bit conversion followed by widening for amounts below 2⁶⁴.
   Convert amounts at or above that boundary directly to 128 bits.
   Each proposal keeps its original rounding or truncation rule.

   A repeated regular proposal or zero direction in a completed batch ends
   the joint search and restores local fitting. The search can stop
   anywhere in a group. Only measured candidates can win.
5. With 2–287 movable coordinates, a [region search](../crates/makoto-learn/src/minimize/regions.rs)
   uses the block fit as one of its moves. The fit usually probes within
   a twentieth of a span of its best input, so on its own it tends to
   stay in the well it starts in. The region search adds three moves.

   * **Search single axes.** Keep the measured costs along each axis
     through the best input. Between two neighbors, descend from both
     at a rate taken from the nearby slopes. The two descents meet at
     the lowest cost those slopes allow. The steepest slope on the axis
     also counts, scaled by the width of the interval over the widest
     one. An unmeasured end is probed two thirds of the way out.
     Evaluate the point with the largest predicted gain over all axes,
     so an axis without any response costs nothing further. When
     the best input moves, carry the costs over as if the axes added
     up. Drop them on an axis if a new measurement misses the
     prediction by more than 0.3 of that axis's cost range. Each axis
     keeps at most 64 points.
   * **Follow a valley.** After each pass over the groups, extend the
     move from an earlier best input to the current one. Both lie on the
     floor of a narrow valley, while a group step crosses it. Double
     the move while the cost falls, then fit a parabola, for at most
     three calls.
   * **Open another region.** Compare the best cost whenever the calls
     spent in a region double. If the latest half brought at most 1% of
     the region's improvement, descend from a new uniform point. After
     that region also stalls, return to the best input overall. Then
     keep alternating.

   Measured gain per call picks the next move. With up to 16 axes the
   search opens with 2(D + 1) calls on single axes. In larger boxes it
   starts with the block fit, since that many calls would delay
   the descent on a smooth cost. After a pass that adds at most an eighth
   of the improvement so far, it tries single axes for 2(D + 1) calls.
   They continue for as many again while they beat the last pass. Each
   later pass competes with the last axis search in the same way. No rule
   looks at the budget, the ceiling or the kind of objective.
6. A hash table maps each weighted sum of offsets modulo 2¹²⁸ to
   an initial slot for duplicate detection. The weights are successive odd
   integers starting at one. For N equal spans, the initial midpoint
   and corner keys use the sum of the weights, N². For a changed group,
   weight each changed coordinate's wrapping difference once.
   For a fitted center with equal spans below 2⁴⁸ and at most 2,048
   coordinates, every weight is below 2¹². Each group of 16 weighted
   terms fits in a 64-bit sum. Widen the group sums to 128 bits
   before adding them. Longer, mixed and larger boxes keep the
   general wrapping sum.

   Start with eight slots per planned call, rounded up to a power
   of two and capped at 1,024 slots. A slot holds a
   one-based observation index or zero if vacant. On a collision,
   advance by one slot, then two, then three and so on, wrapping at
   the table size. This visits every slot. Compare saved sums first
   and check full inputs on a match. The first vacancy proves absence
   because entries are never deleted. Insert there unless the table
   is half full, in which case double it and reinsert the saved sums.
   Proposal order is independent of the hash table's iteration order.
   Allocate the mixed-radix cursor only on fallback. It can always
   produce an unseen point or detect exhaustion. On a supplied
   pool, start with row zero and update the nearest measured neighbor
   of every unused row after each call.
7. The interpreter evaluates every selected point. A failed call aborts.
   Only a measured hit, the output type minimum, exhaustion or the budget
   ends a successful search for a low value. With a requested ceiling,
   missing it produces a report and status 1.

The model uses floating point for distance and proposal scores and for
a parabolic displacement. It computes integer differences before conversion.
The domain, arguments, output ordering, threshold checks and final result
stay exact. Adjacent large integers remain distinct. A poor proposal can
waste a call but cannot manufacture a low result.

For B evaluations and D coordinates, the full observation log still takes
O(BD) storage. The duplicate index adds O(B) entries. With bounded groups,
bounded history for line proposals and few key collisions, the box search
takes O(BD) expected work excluding objective calls. Adversarial collisions
can still force O(B²D) exact comparison work. On P supplied rows, the
nearest-neighbor updates take O(BPD) work and the feature table takes
O(PD) space in addition to the actual data. A large pool with a cheap
objective can be faster to scan directly.

## Reuse from Rust

For arbitrary precision, `makoto_learn::minimize::big::minimize` takes
inclusive pairs of optional `num_bigint::BigInt` endpoints. Use `None`
for each open side. Both this function and `big::minimize_pool` take
an optional target and an optional output type minimum. The winning
measurement is `&run.observations[run.best]`.

The machine-integer API takes a deterministic callback. Encode the input
and output as ordered offsets with lower bound zero. For signed data, do
the conversion in widened or unsigned arithmetic. The endpoint vector
contains inclusive maxima. A callback can capture other read-only data.

```rust
use makoto_learn::minimize::minimize;

let center = (1u128 << 127) + 123_456_789;
let run = minimize(&[u128::MAX], 16, Some(10), |x| {
    Ok(x[0].abs_diff(center))
}).unwrap();
assert!(run.value <= 10);
assert_eq!(run.input[0].abs_diff(center), run.value);
let estimate = run.model.predict(&[center + 50]);
assert!(estimate.is_some());
```

`predict` returns a nearest-neighbor estimate. `observations()` retains the
measured pairs in order. For structured data, pass feature rows to
`minimize_pool` and evaluate the original object by its supplied index.
The callback API relies on the caller for determinism and validity.
The CLI separately enforces Makoto's compiler checks.

## Integer widths and difficult objectives

The [integer benchmark](../examples/learn-minimize/scaling/ranges/README.md)
repeats the same hidden shifts across 8, 16, 32, 48, 64 and 128 bits
and a mixed box with one pinned axis. It measures the first call that
closes 50%, 90% or 99% of the gap from the midpoint to zero. Each run
uses an explicit ceiling and checks its measurements against an
untargeted search. A miss costs the full 256 calls.

```sh
cargo run --release --locked --offline -p makoto-learn --example minimize -- --ranges |
    python3 -S examples/learn-minimize/scaling/ranges.py -
```

At the 90% target, Learn reached all 384 one-dimensional wells, 344 of
448 eight-dimensional wells and 418 of 448 ridges. The terraced objective
gave 448 of 448. The previous solver reached 24 wells and 364 ridges. The
hidden point was found only on the eight-bit domain, where 256 distinct
queries cover every possible input.

A second benchmark covers [30 landscapes and two hopeless controls](../examples/learn-minimize/scaling/regions/README.md)
on 2 to 128 axes with up to 1,024 calls, including rotated valleys,
deceptive basins, jumps, plateaus and interacting axes. Eight of the
formulas were run only once, after the last change to the solver. On
those 1,296 cases Learn closed 90% of the gap on 1,046, the previous
solver on 970 and uniform random search on 346. The report lists where
the new search does worse.

```sh
cargo run --release --locked --offline -p makoto-learn --example minimize -- --landscapes > landscapes.csv
```

## Results under a 64-call budget

Run the [benchmark](../crates/makoto-learn/examples/minimize.rs) from the
repository root.

```sh
cargo run --release --locked --offline -p makoto-learn --example minimize
```

Each family uses 64 reproducible shifts after one warm-up. Uniform random
search with replacement uses the same hidden shifts and the same budget.
Each method stops on its first hit. A miss costs 64 calls in the mean.
The benchmark also prints hits by 8 and 32 calls and median elapsed
nanoseconds per search, including the cheap Rust objective. It excludes
compilation, proof replay, interpreter overhead and post-run assertions.

| Problem and acceptance criterion | Hits by 16, Learn / random | Hits by 64, Learn / random | Mean calls, Learn / random |
| --- | ---: | ---: | ---: |
| Full `u128` absolute distance ≤ 2¹⁰⁸ | 64 / 0 | 64 / 0 | 4.00 / 64.00 |
| Three `u32` axes, sum of distances ≤ 2²⁷ | 10 / 0 | 64 / 1 | 23.45 / 63.69 |
| Two `u32` axes, rotated quadratic ≤ 2⁵⁵ | 29 / 1 | 64 / 4 | 21.03 / 62.17 |
| Four unequal wells on a `u32` ring, cost ≤ 2²³ | 64 / 5 | 64 / 12 | 11.72 / 57.25 |
| One hidden `u32` input, exact match | 0 / 0 | 0 / 0 | 64.00 / 64.00 |

The thresholds are in each objective's own units. The rotated quadratic
uses `(dx + dy)² + 4(dx − dy)²`. The four wells are equally spaced but
only the deepest can meet the target. The absolute-distance family is a
particularly favorable match to the line model. The previous solver took
13.12 calls on the three separate axes, where its fixed cycle of line
searches is close to ideal, and 31.81 on the rotated quadratic. Varying shifts within five
families gives a regression benchmark, with limited evidence about other
objectives. For a comparison with five other solvers on 24 function
families, see the [20 to 640 dimension scaling study](../examples/learn-minimize/scaling/README.md).
It measures first hits at three thresholds under both fixed and
dimension-dependent budgets. A modest increase in dimension can make the
same evaluation cap too small to visit every coordinate.

### Time per search before block proposals

For the original search on an Apple M2 Ultra with rustc 1.95.0 in release
mode, the median of seven runs of the benchmark's reported medians gave
the following times. The [updated comparison](../examples/learn-minimize/scaling/README.md)
reports wall time to a satisfactory input for the current implementation.
The machine was shared, so use these measurements as an indication of
scale. Rerun on the intended hardware and objective.

| Problem | Learn, µs | Uniform random, µs |
| --- | ---: | ---: |
| Absolute distance | 0.58 | 0.17 |
| Three axes | 4.27 | 0.38 |
| Rotated quadratic | 17.27 | 0.29 |
| Four wells | 4.67 | 0.38 |
| Hidden input | 87.54 | 0.13 |

Random sampling finished its budget faster on these cheap objectives.
Those times include runs that **never found a satisfactory input**.
Learn's advantage here is the probability of meeting the target within
the call budget. For costly objectives, compare total elapsed time to a
hit and the proportion of runs that hit, keeping failures visible.

The [Makoto examples](../examples/learn-minimize/README.md) measure a
different workload. With `KAMOTSU_EVIDENCE_CACHE=off`, one warm-up and 11
timed CLI invocations per case, the median elapsed times were 60.7 ms for
`level` and 64.5 ms for `alignment`. Each invocation includes process
startup, package checks, fresh proof search and replay of all 29 obligations
and the interpreted search. The objectives took 4 and 10 queries respectively.
For a caller already holding a checked objective, the Rust API avoids
restarting the driver for each search.

### Reproduce the checks

```sh
cargo test --release --locked --offline -p makoto-learn
cargo test --release --locked --offline -p kamotsu --lib commands::learn
cargo test --release --locked --offline -p kamotsu --test learn
```

The interpreter also runs all six calibration tests and examples.
The native test harness skips the two specification examples with inputs
above `i128::MAX` (K0506). The direct `full_scale` test exercises both of
those settings and the two endpoints in generated code. The minimizer
uses interpreted execution for its measurements.
