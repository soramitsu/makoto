# Which stack bounds follow from the available bodies?

The [offline driver](../bench/src/main.mkt) ran two independent
selection schedules over the same four-layer projection. Each uses
the original 950 jobs, 1,896 links and complete 4,061-entry inventory.
The first [downstream pass](../downstream/README.md) required providers
that were already closed. This extension permits providers to depend on
one another, provided the resulting peak inequalities all hold.

| Evidence in the pinned projection | Count |
| --- | ---: |
| Previously discharged | 324 |
| Additional transfers with a finite provider proof | **22** |
| Total discharged | 346 |
| Transfers with no eligible closed provider | 3,705 |
| Whole opaque bodies | 10 |
| Remaining obligations | **3,715** |
| Jobs with finite summaries | 119 of 950 |
| Closed entry sites | 6 of 38 |

Several obligation records can refer to one function. A finite
provider proves a bound for that transfer even when a different
transfer from the same job lacks a bound. The other 32 entry sites
still have open alternatives. These results concern the abstract
calls and frames in this projection. They do not establish a bound
for the live kernel or show that any particular branch executes.

## Example

A job retains 16 bytes when calling a second job. The second needs
8 bytes and can reach a 64-byte provider through either an original
link or another transfer. The bound for the first job is 88 bytes.
The same result must cover both alternatives, even if a test run
would only visit one.

```makoto
use chain::Hop;
use frontier::Port;
use span::Limit;
use suffix::Job;
use saturate::Label;

fn main() -> u8 {
    let jobs = [
        Job { start: 4, parent: 0, layer: 0 },
        Job { start: 8, parent: 0, layer: 0 },
        Job { start: 12, parent: 8, layer: 0 },
    ];
    let local = [
        Limit { peak: 16, held: 16 },
        Limit { peak: 8, held: 8 },
        Limit { peak: 64, held: usize::MAX },
    ];
    let links = [Hop { src: 1, dst: 2, keep: 8 }];
    let ports = [
        Port { owner: 0, slot: 0, depth: 16, kind: 3 },
        Port { owner: 1, slot: 0, depth: 8, kind: 3 },
    ];
    let keys = [8usize, 12];
    let mut w = [Label { rank: 0, hop: 0, port: 0, peak: 0 }; 3];
    let mut pick = [0usize; 2];
    let mut idx = [0usize; 3];
    let ok = saturate::solve(
        &jobs,
        &local,
        &links,
        &ports,
        &keys,
        &mut pick,
        &mut w,
        &mut idx,
        true,
    );
    if ok && w[0].peak == 88 && pick[0] == 1 && pick[1] == 2 { 0 } else { 1 }
}
```

Use dependencies `callframes`, `downstream` and `closure` as in the
[driver manifest](../bench/Kamotsu.toml). For a real projection, first
establish the local frame certificates, link mapping, complete inventory,
body keys and original summaries as in [the driver](../README.md#evidence).
Pass exactly that immutable inventory to `saturate::solve`. The closure
checker works on the supplied graph. Removing an obligation or inventing
a key would change the theorem's inputs. It cannot validate the original
image mapping by itself.

[The next pass](../remaining/README.md) groups these records by
the provider contracts they could share and verifies the resulting
per-record stack requirements.

## Certificates

For each transfer `pick` names a provider or `usize::MAX`. A match
requires an available immediate body key, compatible return convention
and enough retained caller credit. Opaque bodies cannot pay their own
obligations. A finite provider bound still has to include every one of
its dependencies.

* **Finite bounds.** A `Label` with maximum rank includes the local
  peak and covers every link and selected transfer leaving that job.
  Child peak plus retained bytes must fit the parent peak. The
  [step lemma](src/saturate.proof.mkt) preserves the resulting bound
  along arbitrary finite active prefixes. Repeated zero-cost calls
  are allowed. Overflow, an unsettled positive cycle or malformed
  scratch causes the solver to return false. Discard all results on
  false. An unsuccessful run is inconclusive.
* **Rejected jobs.** A finite rank cites an original link to a job
  of strictly lower rank, or a transfer whose every eligible provider
  has strictly lower rank. Rank zero therefore needs a transfer
  with no eligible provider. For every other unpaid record the checker
  also requires all eligible providers to have finite rank. A cycle
  of equal-rank rejections fails this check.

The [maximality proof](src/saturate.proof.mkt) quantifies over any
alternative set of active jobs and any provider choices satisfying
the same link and matching rules. It even allows circular choices and
ignores the extra peak inequalities of a finite solution. By induction
on rejection rank, including a rejected job would require another
rejected job of strictly smaller rank. `unavailable` then excludes
every alternative closed provider for each unpaid record, including
records from rejected owners. This is a proof about all possible
substitutions **within the supplied graph**. It cannot prove the
missing callees' own stack usage. Additional body certificates,
authenticated callback contracts or justified exclusions of paths
could change the graph. The [strict argument](../strict/README.md)
explains why balancing an otherwise unknown continuation is insufficient.

## Implementation and checks

The [solver](src/saturate.mkt) starts with all jobs available. Each
round removes jobs with unsatisfied dependencies using a snapshot of
the previous round. When no more jobs leave, it propagates peak
inequalities on the survivors and runs `check` over the result. The
reference scans the entire job list for each lookup. The optimized
schedule indexes the least demanding candidate per body key once
per round, comparing complete keys after hash collisions. Both run
the same independent rejection checks over the original jobs. Scratch
is linear in jobs plus inventory size. The driver verifies all picks,
ranks, explanations and peaks across schedules before timing.

The line `closure 3737 22 3715 10 119 32 3` reports the prior residual
count, new payments, remaining records, opaque subset, finite jobs,
open roots and largest rejection rank. The `saturate` lines time four
complete solves including verification. Across four 512 KiB launches
the reference median was 393 ms and the indexed median 13.5 ms. The
indexed schedule won 31 of 32 pairs. Its range was 5–395 ms on this
busy host. See [reproduction](../README.md#reproduce).

All 2,768 library goals replayed including dependencies. All 89 cases
agreed in the interpreter, checked native builds, ASan and TSan.
Interpreter coverage was 247/271 executable lines. The standalone
example ran with 2,771 goals. Tests cover a chain of rejections,
colliding keys, a cheaper rejected provider, insufficient caller
credit, incorrect peak, stale rejection, positive and zero cycles and
nonreturning transfers. Relaxing strict rank descent to equality in
a disposable copy left the `earlier` obligation open. The full
[driver](../README.md#checks-and-timing) also verifies the original
downstream results independently.
