# Stack bounds for the next 38 diagnostic calls

This example extends [the pinned caller proof](../pinned/README.md)
through four callee layers for one archived build. It reads the same
file offline and never invokes kernel code. The portable proof and
tests work without that file.

All 15 direct and 23 nested sites passed the local frame check.
The first layer closes two direct and two nested sites. Following
the next calls closes one more direct site. Checking frame-pointer
restores also closes one more nested site. Across four layers the
[chain proof](#following-calls-beyond-the-first-body) therefore closes
**three direct and three nested sites**. All 32 others still reach
transfers that need independent evidence. A zero downstream allowance
rejects the combined request. The [strict checker](strict/README.md)
now verifies an individual route to such a transfer at every one of
the 32 open sites. A finite balanced continuation can exceed any
proposed room in the model. No single bound covers all of them
without additional facts.

With 32 live bytes, an initial count of zero and threshold four,
the known caller reserve is 2,256 bytes. A hypothetical downstream
bound of 64 bytes gives 400 additional bytes at one layer and
1,552 at four layers. These are different hypotheses. The 64 bytes
must cover all work beyond whichever layer was checked. Neither
hypothesis is established by the file.

## Example

The example reserves 16 bytes and enters a loop. One branch calls
another function and repeats. The other releases the frame and returns.
The checker visits the loop once and verifies that each trip back
to the branch starts with the same 16 bytes live.

```makoto
use span::Step;

fn loop_example() -> bool {
    let p = [
        Step { kind: 4, arg: 16, bytes: 16 },
        Step { kind: 2, arg: 4, bytes: 0 },
        Step { kind: 3, arg: 0, bytes: 0 },
        Step { kind: 1, arg: 1, bytes: 0 },
        Step { kind: 5, arg: 16, bytes: 16 },
        Step { kind: 6, arg: 0, bytes: 0 },
    ];
    let mut d = [0usize; 6];
    let mut queue = [0usize; 6];
    let t = span::infer(&p, &mut d, &mut queue);
    t.peak == 16 && t.held == 16 && d[5] == 0
}
```

Discard the labels if `peak == usize::MAX`. Otherwise `peak` bounds
the local displacement. A finite `held` bounds the local bytes still
live on every outgoing transfer. A value of `usize::MAX` for `held`
rules out such transfers. In the example a downstream bound of 80 bytes
would give a 96-byte total. The local proof alone cannot supply the 80.

## Evidence

1. The [driver](bench/src/main.mkt) validates all four entry paths and
   the admission body with `envelope::verify`. It collects the 15 open
   rows other than the marked admission, then the 23 calls from that
   body. `attached` checks a reverse map against every row and
   instruction. Direct keys must match their checked row arguments.
   Nested keys must match the signed displacement at the call in
   the immutable image. Only exact function-start directory intervals
   of 1 to 4,096 words are accepted.
2. [`span::infer`](src/span.mkt) assigns each reachable instruction a
   stack displacement. It rejects incompatible incoming labels and
   missing successors. [`certify`](src/span.spec.mkt) independently
   checks the entry, every labeled row, both branch arms, direct
   stack access extents and ordinary returns. Padding can stay
   unlabeled only if no labeled instruction points to it. Each label
   enters the queue at most once. This takes linear space and time.
3. [`span::prefix`](src/span.proof.mkt) proves by induction that
   displacement computed from the steps equals the label at the
   start of each instruction. It bounds the before and after depths
   and the exclusive end of each recorded access. An ordinary return
   restores zero displacement. The proof quantifies over all
   finite prefixes including repeated back edges.
4. `span::reserve` checks exactly 38 reports. It takes a maximum
   over alternatives, with 128 bytes for the suspended admission
   only on nested paths. It rejects missing downstream budgets and
   arithmetic overflow. `span::compose` bounds an active instruction
   or its outstanding subtree including the caller. Use
   `ledger::fits` for the counter-dependent capacity test.

```text
total(site) = max(peak, held + further)     when further work is reachable
total(site) = peak                         otherwise
extra       = max(128, max direct totals, 128 + max nested totals)
capacity   >= live + 736 + 496 * nest::bound(seed, limit) + extra
```

The formulas apply only to successful results on the same image.
`further` must cover the full additional stack of any outstanding
transfer including any downstream reentry. Zero requests a closed
proof. Rejection uses `usize::MAX` even when the candidate capacity
is itself `usize::MAX`.

## Following calls beyond the first body

Use [`chain::solve`](src/chain.mkt) to combine verified reports when
more bodies are available. In this example the first body peaks at
64 bytes and holds 32 bytes during a call. Its child peaks at 48 bytes.
The combined requirement is 80 bytes. In the second case the child
keeps 16 bytes during an unresolved transfer, so adding a hypothetical
64-byte downstream cost raises the answer to 112.

```makoto
use span::Limit;
use chain::Hop;

fn example_chain() -> bool {
    let leaf = Limit { peak: 48, held: usize::MAX };
    let mut local = [Limit { peak: 64, held: usize::MAX }, leaf];
    let links = [Hop { src: 0, dst: 1, keep: 32 }];
    let mut reports = [Limit { peak: 0, held: 0 }; 2];
    let ok = chain::solve(&local, &links, &mut reports, true);
    if !ok || chain::cost(reports[0], 0) != 80 {
        return false;
    }
    local[1] = Limit { peak: 48, held: 16 };
    let limited = chain::solve(&local, &links, &mut reports, true);
    limited && chain::cost(reports[0], 0) == usize::MAX
        && chain::cost(reports[0], 64) == 112
}
```

A `Limit` supplied as a local report records only the unresolved
transfers after removing the ones represented by links. Keep a link
for each removed transfer. `chain::attach` rechecks `span::certify`
on the annotated steps, checks the caller and destination of each
link and enforces the actual number of bytes suspended. An unresolved
transfer carries `usize::MAX` in its argument and must be covered by
the local `held` field. An unsupported child is charged from entry as
`{ peak: 0, held: 0 }`. This cannot pass a zero-allowance check.

[`chain::certify`](src/chain.spec.mkt) checks the local and child
inequalities independently of the traversal schedule. In mathematical
notation a link from `a` to `b` retaining `k` requires

```text
peak[a] >= k + peak[b]
held[a] >= k + held[b]    whenever b has unresolved work
```

In the second line `a` must also have unresolved work. A closed
report uses a sentinel distinct from every real retained depth.
[`chain::prefix`](src/chain.proof.mkt) proves these inequalities
compose over arbitrary active chains. Even repeated zero-cost cycles
are allowed. A positive-retention cycle cannot satisfy them without
another bound. `chain::active` adds the current instruction and any
additional work at a marked transfer. The induction uses the depth
at each actual call. This keeps independent peaks from adding up.

The solver attempts at most one pass per node before checking the
candidate. Reverse order propagates children first on the layered
graphs. `chain::combine` reduces the root reports to one known peak
and one maximum retained depth, including the admission adjustment
on the nested group. `chain::cost` then takes constant time per
query. `placement` proves that a passing result covers every root.
The `threshold` lemma states precisely how much further stack can
fit when a frontier remains. Given room `R` above the caller stack,
the peak must fit and the supplied downstream bound must be positive
and no greater than `R − held`.

### Checking a restore from the frame pointer

If the first pass rejects a deeper body, the driver can retry with
a second label at each step. A concrete label means `FP − SP` in
bytes. `usize::MAX` means unknown, including function entry.
Establishing `FP = SP + k` sets the label to `k`. A stack growth of
`j` increases a known label by `j`. A possible overwrite forgets
the label. The driver also forgets distances that would be negative
or unrepresentable. Returning calls must preserve the caller's FP.
The mapping from instructions to these effects is trusted.

For a known distance `b`, restoring `SP = FP − k` changes stack
depth by `k − b`. Restoring `SP = FP + k` releases `b + k` bytes.
[`relative::reset`](src/relative.mkt) emits an ordinary frame step
or rejects an unknown distance or overflow. The queue proposes a
label on the first visit. [`relative::certify`](src/relative.spec.mkt)
checks all incoming edges and the original stack conditions. The
[`faithful` induction](src/relative.proof.mkt) uses the actual signed
FP distance along a path, with arbitrary values at entry and after
a clobber. It proves every known label agrees with that distance and
each rewritten step changes depth by the original amount. Applying
`span::prefix` then bounds the stack for every finite path.

In the executable `restores` example, a 32-byte frame sets FP 16
bytes above SP. After another 32 bytes of growth, restoring SP from
FP releases 48 bytes. Releasing the last 16 returns to entry depth.
The checker also rejects a branch that bypasses the FP assignment
even when the two incoming stack depths match.

### What the file run establishes

The driver starts at the same 38 calls. It follows immediate calls
with modeled continuations and direct exits with a released frame.
It shares a body within one layer when entry and incoming stack
credit match. A layer counts one body on the active call chain.
The driver repeats the calculation for one through four layers.
Unresolved transfers remain charged at the fourth layer. The native
driver reserves 2,048 jobs and 16,384 links and rejects measurements
that exhaust either limit. These resource limits do not appear in
the general chain theorem.

Each `summary` line reports the layer limit, number of jobs, jobs
left opaque, links, closed direct sites, all closed sites, roots
reaching an independent transfer, roots reaching only an unsupported
body among those two classes, known peak and retained depth. The
last two columns include the nested admission charge. Jobs count
contexts, including repeat visits at different depths.

| Layers | Jobs | Opaque | Links | Closed / 38 | Transfer | Body only | Peak | Held |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 38 | 0 | 0 | 4 | 14 | 0 | 336 | 336 |
| 2 | 108 | 0 | 111 | 6 | 32 | 0 | 672 | 672 |
| 3 | 340 | 5 | 616 | 6 | 32 | 0 | 1,056 | 1,056 |
| 4 | 950 | 10 | 1,896 | 6 | 32 | 0 | 1,488 | 1,488 |

A separate run without the frame-pointer retry left 34 opaque jobs at
four layers. The retry validated 24 of these jobs, leaving ten charged
from entry. All roots that reach an opaque job also reach a separate
transfer obligation. Of the 34 sites open at layer one, two now close.
The remaining 12 direct and 20 nested sites all carry transfer marks.

`chain::explain` checks decreasing distance to an unresolved reason
using a forward link for each inherited mark. It checks that every
edge propagates the stronger mark. `necessary` proves that each
marked report must have a finite `held` value under **every**
valid assignment of bounds preserving these terminal obligations.
In particular the 32 transfer marks persist even if more layers
of ordinary calls are checked. The transfer category includes
indirect calls, traps, missing continuations and exits without
a modeled restoration. The checker does not assume these syntactic
paths are feasible. Proving a path impossible could change the result.

For the current four-layer graph with remaining room `R`, the
unverified work must fit in `R − 1,488` bytes, where `R` excludes
the caller charge. For example, if `R = 2,000`, the largest
admissible frontier budget is 512 bytes. A proof of that budget
would still have to come from the outstanding contracts. Simply
supplying a larger number does not prove that a real stack fits.

## Obligations for the remaining 32 sites

The four-layer projection proves stack bounds **up to each unresolved
transfer**. It also provides a sufficient test for continuing through
checked providers. No authenticated projections of those providers
are available in this run. Each of the 12 direct and 20 nested open
sites still reaches independent work. The six closed sites need no
additional evidence within this model.

[`frontier::trace`](src/frontier.mkt) starts a direct body with zero
additional bytes and a nested body with 128. It computes the largest
incoming stack charge at every job. For a link from job `i` to job `j`
suspending `k` bytes, the check is

```text
live[j] >= live[i] + k
```

For each non-root job it also checks a link attaining equality from
an earlier job. [`prefix`](src/frontier.proof.mkt) proves these
charges cover every path from a root. `least` follows the witnesses
back to the roots to prove no smaller assignment satisfies the same
constraints. This is optimal for the projected graph. Some branch
combinations may be impossible on a real execution.

After `chain::attach` checks the links, `frontier::gather` records
each remaining transfer by job, instruction slot, depth and transfer
kind. [`inventory`](src/frontier.spec.mkt) verifies the mapping in
both directions. A rejected body has a single whole-body obligation
at entry. A slot number is local to one immutable projection. Keep
the image, job order and bindings together. Discard a partial result
on failure. The driver reserves space for 32,768 obligations and
rejects an exhausted workspace.

For room `R` above the handler and reentry charges, first check
`frontier::peak` against `R`. At each obligation the exact remaining
allowance is

```text
credit = R − live[owner] − depth
```

`frontier::available` rejects underflow or malformed input with
`usize::MAX`. Zero here means no additional space. A provider must
still prove zero use. `optimal` proves that choosing different
incoming bounds cannot rescue a peak rejected by the least solution.

### Results on the pinned file

Each `frontier` line gives the layer count, number of obligations,
smallest credit and count with greater credit. The example uses
`R = 2,000` bytes to compare the old uniform allowance with the new
individual limits. The file does not establish that room is available.

| Layers | Obligations | Minimum credit (bytes) | Greater credit |
| ---: | ---: | ---: | ---: |
| 1 | 134 | 1,664 | 131 |
| 2 | 645 | 1,328 | 634 |
| 3 | 1,720 | 944 | 1,709 |
| 4 | 4,061 | 512 | 4,037 |

At four layers there are 4,051 transfer records and ten whole-body
obligations. They include repeated contexts and the effects of the
cutoff. These counts describe neither distinct callees nor a number
of simultaneous calls. Exactly 24 obligations need the tightest
limit. At each layer the driver checks the forward peak against
the earlier reverse calculation, checks exact fit and a one-byte
shortfall wherever possible, and verifies rejection of the empty
provider bank, both for the whole list and for each entry.

### Supplying provider evidence

`frontier::provide` requires a program for every recorded port in
order. It checks identity, segment bounds and a fresh
[`span::certify`](src/span.mkt) replay over the provider's own
instructions and labels. `frontier::discharge` rejects open calls,
inadequate headroom and invalid returns. A normal call may return
at its entry depth. An exit retaining a frame needs a provider
without any reachable ordinary return. This conservative rule
cannot certify a provider that restores the caller by another
mechanism. The [`body` and `inside` lemmas](src/frontier.proof.mkt)
bound both instruction depths and access extents on admitted paths.

The checks assume the supplied graphs cover all behavior possible at
their corresponding ports. A matching key does not authenticate an
external implementation or identify every possible target. The
[portable example](providers/README.md) demonstrates complete checked
providers, negative controls and capacity reuse on synthetic data.
Those graphs are never supplied to the file driver.

## Closed downstream providers

[The downstream proof](downstream/README.md) uses the same immutable
jobs and complete inventory. It accepts a previously closed subtree
when its body key matches an immediate destination and the new caller
provides at least the required incoming credit. Its closure must be
established in the original graph. It cannot depend on any other
proposed replacement.

This discharges **324 of 4,061 obligations** in the four-layer run.
Of those, 152 require a positive provider peak. There are 3,727
unresolved transfer records and ten opaque bodies left. These
remaining paths still affect all 32 open roots. The original
`frontier` and `strict` lines describe the inventory before this pass.

For work below the first transfer, the new maximum known peak is
1,296 bytes and the maximum suspended depth at a remaining transfer
is 1,280. With a verified positive allowance `F` for the remaining
work, `max(1296, 1280 + F)` bounds that portion across the 32. The
formula starts below the first source frame, so it cannot replace
the original caller-inclusive threshold.

## Reusing mutually dependent proofs

[Checking every provider choice](closure/README.md) closes 22 more
transfers. A surviving provider may depend on other survivors when
all their peak inequalities hold. The checker proves that **3,715
records remain** after exhausting the existing jobs, even when
providers may be mutually dependent. They comprise 3,705 transfers
and ten opaque bodies. The six closed roots and 32 open roots are
unchanged. The `closure` line follows `downstream`. The earlier
conditional bound uses the allowance at the earlier frontier.

## Evidence required for unresolved transfers

The [requirement checker](remaining/README.md) groups 2,682 records
by compatible destination into 602 requirements. It preserves another
1,033 records individually, including the ten opaque bodies. Thus
**1,635 provider contracts** could cover all 3,715 obligations if
valid for every use and its caller credit. The checker establishes
the conditional bound for every record.

The [extrema checker](remaining/tight/README.md) verifies that every
group has a use attaining its credit and a use attaining its retained
depth. They can be different calls. For every head and nonnegative
peak, `review` proves the group's two inequalities equivalent to the
charges for **all** its uses. The pinned run passed these checks on
the same 1,635 requirements. This establishes the exact numerical
contract required at each head in the projection.

The [provider checker](remaining/contracts/README.md) separately
checks supplied abstract programs against those contracts. The
pinned input has no authenticated implementations for the remaining
heads. Both admission schedules rejected an empty bank even with the
largest nonsentinel room. This negative control makes no assumption
about actual stack capacity. All 3,715 records remain open.

The [incremental checker](remaining/contracts/partial/README.md)
also accounts for the uncovered records when only part of the bank
is available. Both schedules on the pinned input report
`providers 1635 0 3715 0`. The four columns count open groups,
admitted groups, open records and covered records. The driver
independently counts the heads and uses in the original terms and
rejects a mismatch. A new binding can affect multiple uses. Its
admission still requires evidence for that provider's behavior.

[Packet authentication](remaining/contracts/partial/auth/README.md)
binds the inputs and provider programs to a separately trusted
authority and scope. [Complete coverage](remaining/contracts/partial/auth/closed/README.md)
requires an admitted program for each outstanding use and checks
the expected totals. The synthetic benchmark uses the same counts
as the pinned run. It supplies no evidence about the actual providers.

## A common stack guarantee

The [uniform reduction](remaining/tight/uniform/README.md) gives
another route to the numerical proof. It takes one certified
inventory and computes the smallest available incoming credit
and the largest retained displacement over every open group.
The driver checks these values a second time while counting groups.
The `uniform` output columns give the group count, minimum credit,
maximum retained bytes and the already paid peak.

For a shared guarantee of at most N bytes of incoming need and P
bytes of additional stack, the proof checks every use at once.
N must fit the minimum credit. Room must accommodate both the
already paid peak and the maximum retained bytes plus P. Include
the separate local peak at the same origin. Each extreme is
attained, so these tests are necessary as well as sufficient for
charging every use the same limits. Distinct provider-specific
bounds may be less conservative.

The reduction avoids the need for separate numerical checks on
every candidate budget. It leaves a substantive proof obligation.
A trusted system-wide guarantee must actually bound every
downstream execution and restore the required caller state. The
scan proves no such property about the implementations. The
[portable benchmark](remaining/tight/uniform/bench/README.md)
measures query costs independently.

The verified run on the pinned file returned the following two
rows.

```text
uniform 1635 0 1488 1488
providers 1635 0 3715 0
```

The separate local peak was also 1,488 bytes. The exact common
numerical requirement is **zero incoming credit needed** and
**at least 1,488 + P bytes of room** at the projection origin,
where P is a proven bound on additional stack, including nested
work. Zero credit does not imply zero extra peak. With a hypothetical
64-byte peak this would require 1,552 bytes. The scan neither
establishes that hypothesis nor admits any provider.

## Assumptions that remain

The stack result concerns the projected paths on the file checked
below. The driver trusts the mapping of the directory and machine
instructions into steps. It covers the modeled immediate SP changes,
writeback saves and restores, ordinary SP-relative widths and branch
forms. Other straight-line instructions must preserve SP and have
no unmodeled stack effect. An unsupported addressing mode or an
inconsistent depth rejects the local certificate. For a deeper
callee, the entire subtree then needs an independent contract.
The driver checks bounds and site bindings. It does not formalize
the entire instruction set.

For a direct callee, `incoming` can charge part of a non-writeback
load to the live frame of its caller. The reverse map checks that
this credit equals the depth of the actual calling row.
[`spine::matched`](../src/spine.proof.mkt) relates it to the caller's
active stack. If the load ends at byte `e` above SP and the calling
row holds `c` bytes, the local check requires `max(0, e − c)` bytes.
Thus `e` fits across the two frames. Stores, growth and restoration
get no such credit. The original 23 admission calls get zero credit.
For deeper child calls the driver uses the current frame's verified
displacement. This proves a footprint bound only. Valid arguments,
data contents, object lifetimes and
the integrity of stored return links are separate obligations.

A resumed call must restore SP. The model charges exits, traps and
out-of-interval transfers for all subsequent work until the suspended
caller can safely resume. The proof derives restoration at kind 6.
Kinds 7 and 8 may leave bytes live. If those exits resume a caller,
restoration must follow from a separate contract. Hidden reentry,
asynchronous effects, indirect accesses, faults and stack switching
need independent justification. The [counter contract](../reentry/README.md)
is still required. The file provides neither a downstream stack budget
nor the available runtime capacity. No unconditional live-kernel
stack guarantee follows.

## Checks and timing

The [frame](src/span.mkt), [restore](src/relative.mkt),
[chain](src/chain.mkt) and [frontier](src/frontier.mkt) modules
replayed 1,520 library goals. The [strict extension](strict/README.md)
replayed 1,883 including the library. The [downstream checker](downstream/README.md)
replayed 2,287 and the [closure checker](closure/README.md) replayed
2,768. The [requirement checker](remaining/README.md) replayed 2,938.
The extrema and provider libraries replayed 3,135 and 3,337 goals.
The incremental library replayed 3,686 and the uniform library
replayed 3,254. The [driver](bench/src/main.mkt) replayed 9,509
including dependencies.
All ten suites agreed in interpreter, checked native, ASan and TSan
runs. They cover 59 library cases, 71 with strict admission, 81 with
downstream substitution, 89 with closure, 95 with grouped evidence,
107 with extrema, 100 with provider checks, 104 with incremental
checks, 117 with uniform budgets and 294 integrated cases.
Interpreter coverage was 693/745
library lines, 147/164 strict lines, 272/302 downstream lines,
247/271 closure lines, 108/116 requirement lines, 102/108 extrema
lines, 205/226 provider lines, 182/201 incremental lines, 97/98
uniform lines and 343/1,629 driver lines.
File-dependent tests run separately.
Both Makoto examples above built and ran as stand-alone programs.

Controls cover inconsistent local joins, stack underflow, depth drift,
unlabeled successors, excessive access, missing costs, overflow,
positive and zero cycles, wrong amounts retained by callers, incorrect
targets, unknown continuations and invalid explanation paths. The
driver accepts an incoming read ending exactly at the caller limit,
rejects one byte less and rejects a store at the same offset. Eight
deliberate changes to the chain checker in a disposable source copy
left nine proof goals open. A second copy with an incorrect reset,
a lost clobber check, a missing branch check and a forged entry
condition left six goals open. The ten independent single-fault
frame controls in the earlier one-layer run also failed replay.
In a third copy, eight edits to the admission amount, attaining
link, transfer list, remaining amount, return and receipt checks
opened eight goals across those checks.

The earlier 9,378-goal release reproduced its executable and Ofuda
byte for byte on a locked rebuild. The benchmark figures below
describe that earlier run. Both versions use an unreviewed local
stage S0 build with a trusted native backend. For the new driver,
independent verification regenerated and replayed all 9,509 goals
without cache or search, reproduced the executable byte for byte
and accepted the listed capability policy. The offline run matched
the pinned digest and both independent counts.

### Native benchmarks

`terms` times 32 runs of requirement grouping and independent replay.
Both schedules compare all keys in full. The optimized schedule uses
a temporary index to avoid scanning all prior records on each lookup.

`saturate` times four closure solves and complete certificate checks.
Each solve compares provider keys using scans or a new index of
surviving jobs per round. The driver compares every field of the
results before recording times.

`reuse` times 32 full passes of downstream provider selection,
graph propagation and validation. The reference scans every job
for each candidate destination. The optimized version builds an
index of originally closed jobs with linear probing and full key
comparisons. It keeps the least required caller credit for each
key. Index construction is timed. Before measurement the driver
cross-checks all selections and both fields of every report.
It allocates the shared workspace on the heap before starting
the timer.

The benchmark runs both graph schedules and compares every value
in all 950 reports. The `strictbench` lines time 256 solves and
independent checks of the routes from all 950 jobs. The reference
repeats forward passes and the optimized schedule propagates in
reverse link order. The two searches must agree on every classification
before timing. The `trace` lines cover 1,024 forward bound
calculations, each with a certificate check and a transfer query.
The reference relaxes the graph from the last link to the first.
The fast order starts with parents and attempts verification after
one pass, continuing if the input was out of order. The driver
compares every incoming charge before timing.

It cross-checks every allowance from 0 through
4,096 bytes, including rejection at zero. Lines beginning with
`links` time 256 solves plus certificate checks and capacity queries.
The reference propagates parents first, the other visits children
first. Lines beginning with `budget` time 262,144 reserve queries.
The reference scans all 38 reports for each query. The optimized
schedule combines them once per timed batch and applies `chain::cost`
to each query. Columns following the name give the shift, schedule,
milliseconds and checksum. File IO and initial projection are outside
these timed loops.

The remaining numeric lines time 64 different one-layer budgets,
including an exact fit and a one-byte shortfall per budget. The
reference rereads the projections and verifies all sites for each
budget. The grouped schedule shares identical nested bodies and
keeps the reports for 8 or 32 layouts under one immutable borrow.
Direct sites are always checked with their own caller depths.
Columns are shift, layouts per validation, milliseconds and a
checksum of the 64 reserves.

All **288 paired checksums** matched across four launches of the
release under a 512 KiB process stack limit. Each launch
alternated the order of the two implementations. Values below are
medians of 32 measurements per implementation and workload.

| Work per batch | Reference ms | Optimized ms | Optimized faster |
| --- | ---: | ---: | ---: |
| 32 requirement groupings with replay, indexed | 443.5 | 1 | 32/32 |
| 4 closure solves over all transfers, indexed | 754 | 10 | 32/32 |
| 32 downstream substitutions over the full inventory, indexed | 1,024.5 | 3 | 32/32 |
| 256 strict route searches and checks, children first | 66.5 | 26.5 | 22/32 |
| 1,024 incoming charge calculations, parents first | 183 | 30 | 27/32 |
| 256 graph solves, children first | 6 | 4 | 23/32 |
| 262,144 budget queries, combined report | 159.5 | 0 | 32/32 |
| 64 one-layer layouts, groups of 8 | 656.5 | 13 | 32/32 |
| 64 one-layer layouts, groups of 32 | 614.5 | 2 | 32/32 |

The timer counts whole milliseconds. A zero means both readings fell
in the same tick. The combined report eliminates repeated 38-entry
scans. Grouping cuts full validations from 64 to eight or two.
The host was contended. Individual indexed substitution batches
ranged from 1 to 136 ms. These timings measure the offline checker. They
give no information about execution time or available stack inside
a running kernel.

## Reproduce

Use the repository's pinned Makoto 0.2 tools. Only the last block
requires the reviewed file. Use the exact build
`xnu-13432.61.2~6/RELEASE_ARM64_T6020`. Stop on any digest mismatch.
Run in the same shell from the repository root.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
base=learn-stack-diagnostics
for part in learn-stack-bound "$base" "$base/reentry" "$base/helpers" "$base/pinned" "$base/calls" "$base/calls/strict" "$base/calls/downstream" "$base/calls/closure" "$base/calls/remaining" "$base/calls/remaining/tight" "$base/calls/remaining/tight/uniform" "$base/calls/remaining/contracts" "$base/calls/remaining/contracts/partial" "$base/calls/bench"
do
    mkdir -p "$out/$part"
    cp -R "examples/$part/src" "examples/$part/Kamotsu.toml" "$out/$part/"
done
p="$out/$base/calls"
b="$p/bench"
for pkg in "$p" "$p/strict" "$p/downstream" "$p/closure" "$p/remaining" "$p/remaining/tight" "$p/remaining/tight/uniform" "$p/remaining/contracts" "$p/remaining/contracts/partial" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/goals.json"
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info" > "$pkg/tests.log" 2>&1 || { cat "$pkg/tests.log"; exit 1; }
    cat "$pkg/tests.log"
    if grep -q 'result differs' "$pkg/tests.log"; then exit 1; fi
done
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/callbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$b" build --release --native-proofs --unreviewed --locked
shasum -a 256 -c "$out/first.sha256"
printf '%s\n' '[capabilities]' 'allow = ["io","alloc","env","fs","time"]' > "$out/read.toml"
kamotsu --package "examples/$base/calls/bench" verify --unreviewed --policy "$out/read.toml" "$bin.ofuda" "$bin"
```

```sh
kernel=/System/Library/Kernels/kernel.release.t6020
echo "94d455e337f6f47d76a198e6961b097403f7a795cb8ab4ce2107ca8e2c7e49dc  $kernel" | shasum -a 256 -c
for trial in 1 2 3 4
do
    (ulimit -s 512 && "$bin" "$kernel") > "$out/run$trial"
done
```
