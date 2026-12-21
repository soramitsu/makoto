# Stack bounds through diagnostic helpers

The [diagnostic reentry model](../reentry/README.md) uses a counter to
limit the number of retained frames. This package proves the normal
return rule for a 146-row model of its admission helper. It also checks
a shared graph of supplied callees and accounts for their active frames
and recorded accesses. These are **conditional bounds for normalized
graphs**. The tests and native measurements use synthetic callee bodies.

The [pinned file checker](../pinned/README.md) validates the admission
path and the caller's stack effects against the T6020 image. It retains
the separate allowance for external calls.

## Example

The executable [`certificates` example](src/ledger.mkt) has one direct
call to a 48-byte leaf. An admission call holds its own 128-byte frame.
Its nested calls enter a function with a 16-byte frame which calls the
same leaf. The two levels together need 64 bytes. Direct and nested
calls are alternatives, so `ledger::verify` returns
`max(48, 128 + 64) = 192` extra bytes.

With initial counter zero and limit four, at most three frames are
retained. For 32 bytes already live the certificate needs
`32 + 736 + 496 * 3 + 192 = 2,448` bytes. The [executable examples](src/ledger.spec.mkt)
check both capacities.

```makoto
example fits(192, 0, 4, 32, 2448) == true;
example fits(192, 0, 4, 32, 2447) != true;
```

A rejection means the capacity check could not certify this reserve. The computed bound can
be conservative. For example, the small synthetic dispatch never
reaches the general 736-byte local maximum.

## How to use the checker

1. Supply `spine::Row` and `nest::Mark` slices as in
   [`nest::certify`](../reentry/src/nest.spec.mkt). Event 2 designates
   a call to the admission helper. The binding of those events to the
   modeled helper is part of the input contract.
2. Encode the other callees in a single closed
   [`flow` graph](../../learn-stack-bound/src/flow.spec.mkt). Each
   instruction has an `Op` and a budget. Use global indices within
   this graph. The first row and every bound entry have depth zero.
   A direct call enters a smaller budget, a tail transfer releases
   the local frame, and local branches preserve depth and budget.
   Ordinary accesses record their exclusive end above the stack
   pointer. Include bodies for all reachable call targets.
3. Provide two slices of `ledger::Site { key, entry }`. In `direct`,
   one element per dispatch row, bind each kind-8 call other than event
   2 to its row argument as key. In `nested`, one element per helper
   row, bind each of the 23 [`gate::opaque`](src/gate.spec.mkt) sites
   to its row number as key. Other entries are ignored. Distinct sites
   may share a body.
4. Call `ledger::verify(&rows, &marks, &direct, &nested, &prog, &caps)`.
   Discard `usize::MAX`. The other results are valid only for these
   unchanged inputs. Recheck after any change. For each available stack
   call `ledger::fits(extra, seed, limit, live, capacity_bytes)`. Pass
   `u32::MAX` as seed for an allowance valid for any initial counter.
   A number passed to `fits` alone supplies no evidence about callees.
5. To check a recorded history, `ledger::joined` takes the six
   `nest::trace` arguments followed by cuts and concatenated helper
   paths. For a transition to row index `k` in the history the helper
   record occupies `cuts[k-1]..cuts[k]`. The first cut is zero and
   the last consumes the entire buffer. Each completed admission must
   have its own path from row 0 to 112 checked with the counter at that
   call. Other transitions consume nothing. An active final call
   has no completed record. Check its prefix with `gate::trace`.
   See [`reentered` and `two_returns`](src/ledger.mkt).

## Proof and assumptions

* [`gate::prefix` and `ordinary`](src/gate.proof.mkt) induct over
  arbitrary matching prefixes. They bound the frame by 128 bytes
  and force the return through the fresh readings and comparisons.
  Equality, the wrapped successor case and the greater-than case
  have separate exits. A normal return restores the stack and implies
  `d < limit && limit != u32::MAX`. The converse about actually
  returning would require other conditions, including the canary.
* For repeated checks of **the same ordinary-return path**, run
  `gate::prepare` once. After success, `gate::returns(d, limit)`
  decides whether every edge of that path is admitted for the new
  readings. [`reuse`](src/gate.proof.mkt) proves both directions over
  all unsigned 32-bit pairs. Arbitrary stopped prefixes still require
  `trace`.
* [`flow::from_entry`](../../learn-stack-bound/src/flow.proof.mkt)
  extends the original entry-zero induction to any selected entry.
  Its argument about the matching earlier call proves restoration
  without assuming balanced returns. [`ledger::child`](src/ledger.proof.mkt)
  also bounds ordinary access extents. `returned` proves the dispatch
  memory transition for a completed admission. For a concatenated
  history, `gate::interval` starts at an arbitrary record offset.
  `ledger::records` derives the admission condition at every completed
  call and proves the cumulative helper charge is zero. It needs
  counter stability at admissions and normal memory semantics at the
  other steps. `through` combines
  counter ranking with frame accounting. `inside` and `outside`
  include actual prefixes of bound callee graphs inside and outside
  the admission helper. They quantify over arbitrary finite prefix
  lengths, including nonterminating paths observed for a finite time.
* These results assume faithful normalization of every branch, call,
  frame and stack access, the stated binding of calls to supplied
  bodies, stable limit and counter semantics across the fresh reads,
  and preservation of caller state at the modeled boundaries. Unknown
  indirect calls, unmodeled asynchronous work, hidden reentry, changes
  to the stack, and the amount of stack actually available require
  separate justification. The package does not establish those facts
  for a deployed XNU build. It does not inspect a running kernel.

## Qualification

The library and benchmark replayed 3,629/3,629 and 3,690/3,690
obligations including dependencies. The interpreter, checked native,
ASan and TSan runs agreed on 121 library cases and 124 benchmark
cases. Portable tests covered 303/329 and 72/110 executable lines.
The release exercises the clock and reporting loop separately.
A disposable copy with weakened comparison, branch, segment, key,
site, budget and graph checks left 15 goals open. The locked rebuild
matched both files byte for byte. Independent verification against the
published sources replayed all 3,690 obligations without proof search
or cache. This is a local, unreviewed S0 release with the trusted
native backend.

## Native measurements

[The driver](bench/src/main.mkt) compares fresh checks with reusing the
validated template or graph for groups of 8 or 32 requests. The timed
work includes the first validation in every group. The gate workload
uses a 43-row return path and varies readings, including the wrapped
limit. The reserve workload varies the starting counter, live bytes
and limit, and alternates exact capacity and one byte short. It uses
the small example graph above. Each request checks an independent
arithmetic prediction. Every pair must also match checksums.

Six launches on a shared arm64 host used a 512 KiB process stack.
Each row summarizes 48 alternating pairs. All 192 pairs agreed.

| Workload | Queries per call | Group | Fresh median ms | Reuse median ms | Reuse wins |
| --- | ---: | ---: | ---: | ---: | ---: |
| Admission | 1,048,576 | 8 | 240 | 14.5 | 47 |
| Admission | 1,048,576 | 32 | 259 | 5 | 48 |
| Reserve | 262,144 | 8 | 546.5 | 53.5 | 48 |
| Reserve | 262,144 | 32 | 618 | 6 | 48 |

Wall times varied widely with host scheduling. In particular, the
measured ratios can exceed the change in work. The reproducible
difference is the number of full validations. With groups of 32,
the gate workload checks 32,768 full paths and the reserve workload
checks 8,192 graphs. Every query still performs its own comparison.
These measurements time the Makoto checker on synthetic graphs.
They give no timing estimate for a kernel routine.

## Reproduction

From the Makoto repository root, use the pinned Makoto 0.2 tools.
Keep the temporary directory outside the source packages.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
part=learn-stack-diagnostics/helpers
p="$out/$part"
b="$p/bench"
for d in learn-stack-bound learn-stack-diagnostics learn-stack-diagnostics/reentry "$part" "$part/bench"
do
    mkdir -p "$out/$d"
    cp -R "examples/$d/src" "examples/$d/Kamotsu.toml" "$out/$d/"
done
for pkg in "$p" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/goals.json"
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info"
done
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/helperbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$b" build --release --native-proofs --unreviewed --locked
shasum -a 256 -c "$out/first.sha256"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/timer.toml"
kamotsu --package "examples/$part/bench" verify --policy "$out/timer.toml" --unreviewed "$bin.ofuda" "$bin"
for trial in 1 2 3 4 5 6
do
    (ulimit -s 512 && "$bin") > "$out/run$trial"
done
```

Each output row gives mode (0 admission, 1 reserve), pair number,
group size (1 for fresh), query count, elapsed milliseconds and
checksum.
