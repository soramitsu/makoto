# Constructing a minimum cycle from ambiguous readings

[`blocks::learn`](src/blocks.spec.mkt) assigns sensor values to the
first positions of an orbit. One pass over later transitions can
resolve many independent ambiguities in that order. No table of
predecessors or branch stack is needed.

## Example

Suppose the hidden state advances by one tick between the first six
observations. A single marker M and two disjoint bands give the prefix
`M [0,7] [0,7] [−9,−1] [−9,−1] M`. Later observations include 7 then
0 one tick apart and −1 then −9 one tick apart. Each pair starts at
an unknown delay that permits at least five consecutive ticks.

Five distinct singleton observations force at least five states. The
two uncertain pairs in the prefix allow four orders. Matching the
values in increasing order first gives the cycle `M 0 7 −9 −1`.
The later transitions reverse the two pairs independently. The
resulting cycle `M 7 0 −1 −9` explains the entire log. See
[`pairs`](src/blocks.mkt) for runnable variants using both signed
extremes and a time window ending at `usize::MAX`.

## API

Use `jointblocks` and `widesearch` as in the
[benchmark manifest](bench/Kamotsu.toml). For L observations and cap
C, allocate exactly L visits, L indices and C sensor bands. The last
three arguments are erased proof inputs for an arbitrary rival.
For a ten-row example with cap seven, the call looks like this.

```makoto
let seed = Band { lo: 0, hi: 0 };
let mut path = [Visit { state: 0, delay: 0, saved: seed }; 10];
let mut ids = [0usize; 10];
let mut sensor = [seed; 7];
let none = Model { status: 0, states: 0, entry: 0, tried: 0 };
let m = blocks::learn(&log, &mut path, &mut sensor, &mut ids, [], [], none);
```

| Status | Guarantee |
| --- | --- |
| 0 | Invalid observations or mismatched visit or index lengths |
| 1 | Every explanation has more states than the cap |
| 2 | The path and sensor explain the observations with the minimum possible number of states |
| 3 | The lower bound fits in the cap but the construction is inconclusive |

Only consume the witness on status 2. On valid input `states` always
reports the reading lower bound. A new cycle witness reports L in
`tried`. Other results keep the [free-clock solver](../../free/README.md)
counter.

## Algorithm and proof boundary

1. Reuse `freefit::learn` for validation, interval packing and the
   first cycle attempt. Its disjoint reading intervals give a lower
   bound k against **every** rival, including orbits with tails.
   The k sorted right endpoints stab every reading. Continue only
   when the original timing constraints prevent this attempt and the
   cap allows k states.
2. Match these points to the first k observations. For the smallest
   unused point choose an eligible vacant position with the least
   upper endpoint. This greedy rule finds a matching whenever one
   exists for the fixed points. In any matching that placed the
   point elsewhere, the greedy position held a larger point. That
   larger point also fits the other position, since its upper
   endpoint is at least as large and its lower endpoint admitted
   the smaller point. Exchanging the assignments preserves feasibility.
3. Scan observed descending singleton transitions one tick apart.
   If the two assigned values occur in reverse order in adjacent
   positions and both still fit after an exchange, swap them.
4. For each row in order, test at most k candidate delays beginning
   at its lower limit. The first k ticks cover a cycle. Every delay
   increment is guarded by the upper limit. There is no accumulation
   of timestamps and no increment past `usize::MAX`.
5. Check the resulting witness with `wander::check` against the
   **original** log. Its postcondition supplies feasibility. The
   packing bound supplies minimality. A failed construction leaves
   status 3 intact.

The native contract proves soundness of every definite decision.
The following sufficient class is a separate algorithmic argument.
Consider a marker followed by any number of disjoint two-position
bands, each containing two distinct singleton labels. After one
unit-spaced turn back to the marker, suppose each label appears
explicitly, with optional fully masked observations. Every gap
outside the initial turn permits at least k consecutive delays
except for consistent unit transitions within individual pairs.
The packing has exactly one endpoint for every singleton. Matching
puts each pair into its own slots in increasing order. Descending
requirements exchange just that pair, and repeated requirements
leave it unchanged. Every unrestricted arrival can reach its
required label from any preceding state. A unit transition reaches
its forced successor. Hence the construction attains the lower
bound without enumerating the exponentially many prefix orders.

For general logs, the first k rows may skip positions, a useful
cycle order may require a different matching, or the first feasible
arrival can impede a later one. A tail followed by a self-loop is
another example where the solver can return 3 despite a fit. The
[`tail` example](src/blocks.mkt) checks this explicitly against an
independently supplied witness. Continue with a more general solver
on status 3 if needed.

After the first solver, assignment costs O(k²), orientation and
replay O(Lk), and verification O(L+k). Since k ≤ L, the whole
procedure including the packing fallback takes O(L²) worst-case time
and O(L+C) total storage including caller buffers. The loops never
enumerate the magnitude of a delay window.

See [native comparison, test results and reproduction](bench/README.md).
