# All-branch stack analysis for the T6020 identity handlers

This example follows **both failure calls** in the helper shared by
getuid (24), geteuid (25), getegid (43) and getgid (47). It assumes
no valid ownership, class, allocation geometry or successful return.
It extends the [ordinary-return proof](../learn-stack-identity/README.md)
on one specific XNU image.

The result is conditional. All 571 rows per handler are checked, with
21 ordinary linked calls, one retained recursive call and 16 open calls
to 15 distinct destinations. **Strict mode rejects all four handlers.**
The all-branch graph has a reachable cycle that adds 496 bytes each
time. A fixed finite stack bound requires further information about
runtime state and the open calls.

The [reentry proof](reentry/README.md) adds a counter and a helper
return condition to this graph. It derives the maximum number of
retained calls from an initial word and a comparison limit, including
a conservative choice for an unknown initial word. The bound depends
on the stated memory and external-call assumptions.

The [pinned diagnostic checks](pinned/README.md) connect this graph to
the admission helper in the reviewed file. They check its local frame,
recorded stack accesses and restoration, including the call from the
dispatcher.

The [callee checks](calls/README.md) extend that projection to all
15 remaining direct calls and all 23 nested calls. Four sites have
self-contained projected frames. Following the next bodies and
[checking frame-pointer restores](calls/README.md#checking-a-restore-from-the-frame-pointer)
closes two more. The [chain proof](calls/README.md#following-calls-beyond-the-first-body)
accounts for 1,896 links across four layers. It derives a conditional
bound and rejects an unconditional request for the remaining 32 sites.

[Per-transfer obligations](calls/README.md#obligations-for-the-remaining-32-sites)
cover those paths up to each unresolved handoff. The checker accounts
for 4,051 transfers and ten opaque bodies across the four-layer graph.
It computes a separate maximum allowable peak for each one. Proving
that real providers meet those limits requires independent evidence.
The [portable provider example](calls/providers/README.md) shows the
checks using synthetic graphs.

[Strict admission](calls/strict/README.md) traces each open site to
an individual transfer and checks the stack held along that route.
For all 12 direct and 20 nested sites the proof explains why assuming
eventual return and stack restoration still leaves peak use unbounded
in the current model.

[Downstream substitution](calls/downstream/README.md) reuses previously
closed subtrees at 324 matching transfers. The checker verifies a
separate limit for work below the first transfer, with an explicit
charge for further work. The [closure proof](calls/closure/README.md)
discharges another 22 by allowing providers to depend on one another.
The remaining 3,715 obligations still affect all 32 open sites. None
can be paid by any closed subset of the current jobs. The
[requirement checker](calls/remaining/README.md) proves how 1,635
additional contracts could cover every record, preserving each
caller's retained stack and available credit.

## Interpreting the result

For every modeled prefix with at most `limit` dispatcher reentries and
at most `external` additional bytes in any active open call subtree, the
following check suffices.

```text
live + 736 + 496 * limit + external <= capacity
```

* `live` accounts for all stack use before entering the handler.
* 736 bytes cover the deepest included first descent. The 32-byte handler
  and 16-byte helper can retain a 128-byte diagnostic, 16-byte class
  lookup and 48-byte nested diagnostic. The common panic entry adds
  32 bytes and its dispatcher adds another 464.
* Each retained recursive edge adds a further 32 + 464 bytes to the
  envelope. A loop that simply waits or retries within one frame adds
  nothing.
* `external` must cover every nested callee and reentry reached from an
  open site. It is a positive caller-supplied assumption. This package
  establishes neither that assumption nor a runtime value for `limit`.

The [native driver](bench/src/main.mkt) checks the following example on
the pinned image. Its numerical inputs exercise the arithmetic and carry
no claim about the live kernel.

```makoto
let all = wire::group(&data, false);
let closed = wire::check(&data, 24, true);
let enough = wire::budget(&data, 4096, 9920, 2, 4096);
let short = wire::budget(&data, 4096, 9919, 2, 4096);
all && !closed && enough && !short
```

`check` validates one entry. `group` checks all four under one immutable
image borrow. `graph` writes a 571-row certificate to caller-owned
storage and accepts slot 0 for grouped validation. A successful
non-strict graph check means the graph and cycle witnesses passed.
It does not establish any external stack limit. `budget` additionally
checks the requested capacity without wrapping integer arithmetic,
and rejects zero as a proposed external charge.

## Included machine code

Rows are zero based. The four dispatch records and entry bodies differ
but have identical control flow and stack effects. Grouped validation
checks each of those individually and compares the normalized entry
rows. It reads the remaining bodies and function-start table only once.

| Rows | File offset | Local reserve | Role |
| --- | ---: | ---: | --- |
| 0–12 | 9,667,512 / 9,667,564 / 9,667,812 / 9,667,760 | 32 | Slots 24, 25, 43, 47 respectively |
| 13–49 | 4,119,628 | 16 | Shared helper with both diagnostic calls |
| 50–139 | 13,268,572 | 128 | Range, alignment and class diagnostic |
| 140–153 | 13,269,280 | 64 | Ownership diagnostic |
| 154–182 | 4,074,572 | 16 | Class lookup, reserve only on failure |
| 183–194 | 13,266,008 | 48 | Nested range diagnostic |
| 195–209 | 13,228,216 | 32 | Panic entry |
| 210–497 | 3,519,480 | 464 | Dispatcher including the recursive call |
| 498–499 | 3,193,612 | 0 | Returning leaf |
| 500–503 | 3,520,632 | 0 | Terminal wait loop |
| 504–549 | 5,199,400 | 0 | Address conversion leaf |
| 550–570 | 13,188,132 | 0 | Returning status leaf |

The [image reader](src/wire.mkt) validates the selected header fields,
UUID, full sysent records and adjacent LC_FUNCTION_STARTS boundaries.
It checks per-body rolling stamps, decodes signed direct targets, local
branches, SP updates and reviewed direct stack extents, and checks each
open site against the destination below. The external whole-file SHA-256
pin is required. The rolling stamps only detect ordinary drift.

### Proof and counterexample

[spine::matched](src/spine.proof.mkt) uses induction on arbitrary
finite call histories. Calls enter every linked body. Returns use the
saved call index and a second induction on the shorter caller prefix.
A normal root return restores the entry SP. For a prefix with `n`
retained recursive edges the displacement lies in `0..=736 + 496*n`.
`spine::allowance` accounts for live stack and active external use.
Returning external calls must restore SP. A terminal call has no
continuation in the caller.

[wire::witness](src/wire.mkt) validates three walks instruction by
instruction in a separate projected graph. It checks the owner path
to row 195 with 112 bytes retained, the class-failure path through the
nested diagnostic with 240 bytes retained, and a closed walk starting
at row 195. The closed walk consists of these inclusive row runs.

```text
195–223  247–254  265–279  284–285  299–304
375–394  413–414  481–490  195
```

Row 490 calls row 195 again, retaining the 32-byte panic entry and
464-byte dispatcher. The projected graph admits either conditional
outcome and summarizes completed returning calls by their fallthrough.
The witness therefore composes with itself. [spine::exceeds](src/spine.proof.mkt)
proves that for any nonnegative mathematical capacity C, the owner
prefix followed by C + 1 copies exceeds C. Independently,
`spine::impossible` proves that any finite per-row upper bounds respecting
each edge of this cycle would imply `L + 496 <= L` at row 195.

These results concern the **unguarded graph**. Real branch conditions,
global state or nonreturning open calls could rule out repeated
execution. This analysis does not establish that a running kernel can
repeat this walk. It never executes a diagnostic or samples kernel state.

### Open sites

All open rows are direct BL instructions in the dispatcher. The driver
prints the following byte offsets from the reviewed image. These are the
destinations at the edge of the proof. No transitive cost is inferred
from symbol names or frame prologues.

| Row | Target file offset | Row | Target file offset |
| ---: | ---: | ---: | ---: |
| 238 | 9,904,072 | 380 | 3,227,584 |
| 242 | 3,691,712 | 387 | 12,297,124 |
| 245 | 3,691,712 | 405 | 5,187,856 |
| 262 | 6,024,864 | 412 | 9,297,120 |
| 282 | 3,200,608 | 422 | 13,186,984 |
| 372 | 4,135,376 | 467 | 3,522,284 |
| 374 | 3,520,648 | 479 | 3,524,136 |
| 379 | 3,521,700 | 496 | 9,285,124 |

The reviewed binary is `xnu-13432.61.2~6/RELEASE_ARM64_T6020`, UUID
`B428F500-28A5-38B4-A2B2-5C50DEAA7EA9`. The ARM64e interpretation of
the reviewed words, function boundaries, dispatch ABI, authenticated
transfers, ordinary memory accesses, noninterference with saved frames
and terminal classifications remain trusted. The model excludes entry
and return glue, faults, interrupts, stack switches, user-stack usage
and any effects outside the specified transfer semantics.

## Reproduce

Use Makoto 0.2 with `kamotsu` on PATH from the repository root. Only
the release run at the end needs the matching kernel file. Everything
runs in user space against a private file copy.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
for part in learn-stack-diagnostics learn-stack-diagnostics/bench; do
    mkdir -p "$out/$part"
    cp -R "examples/$part/src" "examples/$part/Kamotsu.toml" "$out/$part/"
done
lib="$out/learn-stack-diagnostics"
b="$lib/bench"
for dir in "$lib" "$b"; do
    kamotsu --package "$dir" fmt --check
    kamotsu --package "$dir" check
    kamotsu --package "$dir" proof-coverage --report "$dir/coverage.json"
    kamotsu --package "$dir" test --native --sanitize --coverage-report "$dir/line.info"
done
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/diagnosticbench"
printf '%s\n' '[capabilities]' 'allow = ["io","alloc","env","fs","time"]' > "$out/read.toml"
kamotsu --package "$b" verify --policy "$out/read.toml" --unreviewed "$bin.ofuda" "$bin"
cp "$bin" "$out/first"
cp "$bin.ofuda" "$out/first.ofuda"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
cmp "$bin" "$out/first"
cmp "$bin.ofuda" "$out/first.ofuda"

kernel=/System/Library/Kernels/kernel.release.t6020
echo "94d455e337f6f47d76a198e6961b097403f7a795cb8ab4ce2107ca8e2c7e49dc  $kernel" | shasum -a 256 -c
for run in 1 2 3 4; do
    (ulimit -s 512 && "$bin" "$kernel") > "$out/pair-$run"
done
```

The release performs 25 independent in-memory byte changes, restoring
each before the next check. They cover the header, function starts,
dispatch records, all 15 included bodies, both helper failure calls,
an opaque call and the recursive edge. It separately changes the three
transfer targets in the normalized rows to check that the witnesses fail.
It checks strict rejection, exact fit, one byte short, zero external
charge, unsupported slot and overflow.

These three negative proof controls also failed to certify on disposable
macOS copies. They loosen the transfer credit, undercharge recursion
and weaken strict rejection respectively. Keep the variables above.

```sh
for neg in bend bound strict; do
    mut="$out/$neg"
    mkdir -p "$mut"
    cp -R "$lib/src" "$lib/Kamotsu.toml" "$mut/"
    case "$neg" in
        bend)
            sed -i '' 's/496usize/512usize/' "$mut/src/spine.mkt"
            item=spine::links ;;
        bound)
            sed -i '' 's|(spare - external) / 496|(spare - external) / 495|' "$mut/src/spine.mkt"
            item=spine::fits ;;
        strict)
            sed -i '' 's/p\[i\].kind >= 8/p[i].kind == 8/' "$mut/src/spine.mkt"
            item=spine::certify ;;
    esac
    if kamotsu --package "$mut" prove --native-proofs --item "$item" > "$mut/rejected.log" 2>&1; then exit 1; fi
    grep -F 'error[K0201]' "$mut/rejected.log"
done
```

## Local evidence

Both packages passed formatting and `check`. Every obligation replayed
under `makoto-linear/4`. Native checked execution, ASan, TSan and the
interpreter agreed. Counts overlap. Portable line coverage excludes
the image-specific release run.

| Package | Proof coverage | Tests and examples | Portable lines |
| --- | ---: | ---: | ---: |
| diagnostics | 871 / 871 | 26 | 93 / 459 |
| diagnosticbench | 971 / 971 | 27 | 3 / 173 |

The local unreviewed stage S0 release verified independently with 971
accepted evidence objects, no cache and no proof search. The locked
rebuild matched the executable and Ofuda byte for byte. Raw file SHA-256
values from `shasum` were

```text
cf7fe24877599289c6c2533d48231e063883f7cd96342535c7f4cd54e8d5b887  diagnosticbench
21575d5e18e0c757e2feb35f49f2d9e1c9fbbf8024cce1254e4029d84a48c7c5  diagnosticbench.ofuda
```

Four launches on an Apple M2 Ultra used a 512 KiB process stack limit,
12 alternating-order pairs per launch and 256 sets of four checks per
timed batch. Both methods checked the same dynamically varying capacity
inputs. Each batch required successful validation on every iteration.
All 48 paired checksums agreed. The separate path validates the common
bodies four times. The shared path compares all four entry projections
and verifies the common graph and its witnesses once per set.

| Method | Median batch time | Range |
| --- | ---: | ---: |
| Separate | 99.5 ms | 95–247 ms |
| Shared | 25 ms | 24–59 ms |

Shared validation won all 48 pairs. The median paired speedup was
**4.00×**. These timings measure the checker and exclude file loading.
