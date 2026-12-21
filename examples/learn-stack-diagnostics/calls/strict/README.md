# What prevents a finite bound at the 32 open sites?

[The four-layer run](../README.md#results-on-the-pinned-file) traces
each open entry to **one specific unresolved transfer**. The
[Makoto checker](src/seal.mkt) verifies each selected route, including
the number of bytes still live on arrival. Finding one such route
per open entry is enough to show what evidence is missing there.
The [transfer inventory](../src/frontier.mkt) still checks **every**
obligation when deciding whether a provider bank covers the graph.

| Entry group | Closed in the projected graph | Verified route to an independent transfer |
| --- | ---: | ---: |
| Direct | 3 | 12 |
| Nested | 3 | 20 |

The table describes the pinned offline projection. A route in this
graph may be infeasible at runtime. There is no unconditional stack
safety result for those 32 entries and no conclusion here about
whether the real kernel can exceed its stack.

## Checking a report

Start with the existing `chain::solve` result, local frames and
links. Use the inventory from `frontier::gather` for each body and
preserve the whole-body marker for each opaque job. The caller
still has to establish that the local graph and inventory faithfully
cover the program.

* `seal::solve` accepts these slices, a preferred slot per body, one
  writable `Route` per body and a schedule flag. A preferred slot
  picks a representative if several routes exist. Use `usize::MAX`
  for no preference. The pinned driver prefers transfers that already
  require independent evidence before applying the layer cutoff.
* `seal::check` rechecks the original peak and held-byte inequalities,
  every inventory entry and **every** route. A route either ends at
  the recorded owner with exactly the transfer depth, or follows a
  checked link to a strictly higher job index. Both endpoints must
  name the same transfer. The retained count at the parent must equal
  the child's count plus the link weight. Closed rows use two sentinel
  indices and zero retained bytes. The existing `Limit.held` sentinel
  for a closed job is `usize::MAX`. A live obligation at depth zero
  remains open.
* `seal::admit` reruns the checks. It returns the local peak at an
  in-range closed entry or `usize::MAX` for any rejection. Caller
  charges, actual stack capacity and the fidelity of the projection
  remain separate obligations.

In [the executable example](src/seal.mkt), `routes` constructs a
four-job graph. Job 0 holds 24 bytes while job 1 runs. Job 1 holds
16 while job 2 runs. Job 2 has a transfer at depth zero. A competing
local transfer in job 0 holds eight bytes. Selecting the deeper route
gives a 40-byte charge and an open result even though the known local
and suspended peak is only 56 bytes. Independent job 3 is closed and
is admitted at 20 bytes. The tests reverse the link order, lose a
transfer, change the retained amount and try to relabel job 0 as
closed. They also exercise zero-weight cycles and invalid owners.

## Why restoration alone is insufficient

The [proofs](src/seal.proof.mkt) use mathematical integers for
hypothetical continuation costs. No large allocation or recursion is
performed by the tested executable.

1. `closed` applies the original prefix theorem at any position of
   any modeled call chain. For a closed root the local peak plus
   suspended bytes fits the report and the reached job is closed.
   `excludes` rules out any attached port at such a job.
2. `lower` follows a validated route by induction on the remaining
   job indices. If an enclosing budget vector covers the selected
   owner's depth plus an extra cost `x` and covers each link, its
   root component is at least `route.kept + x`. There is no premise
   about the other transfers' costs.
3. For any proposed finite room `R ≥ 0`, take `n = R + 1`. A permitted
   abstract continuation reserves 16 bytes at a time for `n` steps
   and releases them in reverse. `balanced` proves the two step
   rules, the peak `16n` and a return to zero. `route_peak` and
   `no_uniform_bound` show the peak exceeds `R` even with restoration.
   The budget inequalities themselves are feasible for every fixed
   extra. `slack` and `support` show that adding the extra to every
   checked peak preserves the link and owner inequalities.

This rules out deriving any one finite cap for **all completions
allowed by these facts**. To close a route one needs an independently
checked bound at the transfer or an exclusion proof under the real
entry conditions. The [provider example](../providers/README.md)
exercises the former interface on portable synthetic inputs. The
remaining [runtime assumptions](../README.md#assumptions-that-remain)
apply even if every route is closed.

## Running and timing

Follow [the staging commands](../README.md#reproduce). The portable
suite needs no image. In a separate mutation test, weakening equality
of retained bytes to `<=` left one of 19 `seal::witness` obligations
open. The pinned run adds a `strict` line per layer. Its columns are
layer count, closed direct, closed nested, direct reaching a preferred
transfer and nested reaching a preferred transfer. Counts at layer
one omit unresolved routes due solely to the cutoff. From layer two
through four the output is `3 3 12 20` after the layer count.

The [benchmark](../README.md#native-benchmarks) compares repeated
forward propagation with a reverse pass on parent-ordered links. The
latter falls back to repeated passes on unsorted input. Both finish
with the same independent checker. Before timing, the two searches
must agree on all job classifications. They may choose different
equally ranked witnesses.
