# Every branch of twelve XNU handler graphs

[The driver](src/main.mkt) checks the complete branch set in each
reviewed projection of the pinned T6020 images. There is no selector
for a successful lookup, valid owner or other preferred path. This
gives **conditional bounds**. Every handler still transfers to code
outside its projection. Strict closure fails in all twelve cases, even
with 65,536 bytes. The [diagnostic example](../../learn-stack-diagnostics/README.md)
explains why expanding more calls alone cannot solve this for the
four identity handlers.

## Run a check

After loading and authenticating the two images as in the
[parent example](../README.md), try the condition-variable handler.
This excerpt belongs inside a function returning `bool`. The complete
driver includes file loading, error handling and all twelve examples.

```makoto
use frames::Op;
use paths::Link;
use paths::Site;

let mut p = [Op { kind: 6, arg: 0, depth: 0 }; 2048];
let mut b = [0usize; 2048];
let mut g = [Link { target: 0, rank: 0 }; 2048];
let mut t = [Site { pc: 0, target: 0, held: 0 }; 192];
let r = routes::explore(&k, &boot, 312, 912, false, &mut p, &mut b, &mut g, &mut t);
if r[0] == 0 { return false; }
r[3] == 66 && paths::verify(&p, &b, &g, &t, r[3], false)
```

`explore` returns `[reached, cap, linked, pending, returns]`.
Discard all four buffers if `reached` is zero. The three row arrays
must have equal lengths, at most 2,048 entries, with room for the
entire plan. Only the first `pending` entries of `t` are active.
Pass `true` as `closed` to reject any unresolved transfer. Use that
setting if you cannot supply independent bounds for the open sites.

| Slot | Handler | Reached rows | Local cap (bytes) | Linked | Pending | Returns | Traps | Max held at pending site (bytes) |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 24, 25, 43, 47 | getuid, geteuid, getegid, getgid, each | 50 | 48 | 1 | 2 | 2 | 0 | 48 |
| 75 | madvise | 335 | 448 | 4 | 6 | 8 | 0 | 448 |
| 89 | getdtablesize | 102 | 112 | 4 | 2 | 4 | 0 | 112 |
| 179 | kdebug_trace64 | 418 | 224 | 5 | 12 | 6 | 0 | 224 |
| 312 | psynch_cvclrprepost | 1,594 | 912 | 17 | 66 | 14 | 4 | 896 |
| 372 | thread_selfid | 39 | 32 | 5 | 2 | 3 | 2 | 32 |
| 515 | ulock_wait | 1,788 | 896 | 13 | 72 | 10 | 0 | 880 |
| 544 | ulock_wait2 | 1,770 | 832 | 12 | 72 | 9 | 0 | 816 |
| 516 | ulock_wake | 1,318 | 816 | 8 | 60 | 7 | 0 | 800 |

Rows and sites can overlap between slots. Each local cap includes
nested linked frames. The 912-byte case reserves
`32 + 80 + 160 + 624 + 16`, including alignment slack in the page
query and its helper. Traps are included in the pending column.
There are zero unresolved indirect calls in these projections.
The registered callbacks still require the stated runtime bindings.

## What a caller must establish

[The translator](../src/routes.mkt) follows each conditional in both
directions, including loop edges, and expands the reviewed jump table.
An unexpanded returning call retains its fallthrough. Its callee must
restore the stack on return. A terminal transfer, tail exit or breakpoint
suspends the local graph at a self-loop. The external bound then needs
to cover **all subsequent behavior** through that exit, including any
exception handling or reentry. No successful return from a trap is
assumed.

[The checker](../src/paths.mkt) verifies the graph, both directions of
the site index and the reserve at each transfer. For row `i`, the bound
on bytes held is `b[0] - b[i] + p[i].depth`. This includes earlier
frames. A zero link target means an ordinary accounted row. Targets
3 and 4 denote an unknown indirect call and a breakpoint. A direct
target is a byte offset in its source image. Keep the slot, graph, site
indices, image identities and runtime bindings together.

* Supply one `paths::Claim { pc, target, bytes }` for **each** site in
  report order. `pc` is the normalized row index. The cost must include
  nested calls, diagnostics and reentries. `usize::MAX` means unknown.
  `paths::fits(&t, r[3], &claims, r[1], live, room)` checks the exact
  keys and arithmetic. It cannot establish the truth of a supplied
  cost.
* For a closed child graph, `paths::bind(site, entry, &child_p, &child_b, &child_g)`
  checks the entry against the direct target and validates every child
  row. Failure yields an unknown cost. Independently establish that
  the graph describes that entry in the correct image.
* For many callers, compute `peak = paths::summarize(&t, r[3], &claims, r[1])`
  once. Reject unless `peak.known`. While the inputs and evidence stay
  unchanged, use `routes::fits(peak.bytes, live, room)`. The peak equals
  the larger of the local cap and all `held + bytes` sums. Its index
  identifies a binding site, or equals `r[3]` for the local cap.

[The proofs](../src/paths.proof.mkt) cover every matched finite
prefix, including any number of loop iterations. `prefix` bounds the
retained stack. `all_paths` adds the cost of an arbitrary active
transfer. `nested` composes the bound with a closed child trace.
`reuse` and `least` justify the least capacity for the given claims
and reserves. A modeled root return restores the original depth.
These results do not require termination.

The translation from instructions to rows, register and memory
semantics, authentication, stack alignment, exceptional behavior and
available kernel stack still require separate evidence. The proofs
start at handler entry. See the [parent proof boundary](../README.md#proof-boundary).
In particular, unrestricted reentry in the diagnostic graph admits
arbitrarily large prefixes. This says nothing about which reentries
are feasible on a running machine.

## Native checks and benchmark

Use the parent guide to stage the library, set `out` and `lib`,
create `read.toml` and authenticate `kernel` and `$out/boot.macho`.
The portable checks and proof replay work without either image.
Run from the repository root with the same Kamotsu 0.2 tools.

```zsh
set -e
b="$lib/paths"
mkdir -p "$b"
cp -R examples/learn-stack-routes/paths/{src,Kamotsu.toml} "$b/"
kamotsu --package "$b" fmt --check
kamotsu --package "$b" proof-coverage --report "$b/report.json"
kamotsu --package "$b" test --native --sanitize --coverage-report "$b/lines.info"
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/pathbench"
kamotsu --package "$b" verify --policy "$out/read.toml" --unreviewed "$bin.ofuda" "$bin"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/paths.sha256"
kamotsu --package "$b" build --locked --release --native-proofs --unreviewed
shasum -a 256 -c "$out/paths.sha256"
for n in {0..3}; do
    (ulimit -s 512 && "$bin" "$kernel" "$out/boot.macho") > "$out/pathbench-$n"
done
```

The driver passed 138 tests and examples including dependencies in
the interpreter, native, ASan and TSan runs. Portable driver coverage
was 39/231 lines. Independent S0 replay accepted 2,522/2,522 obligations
without search or cache. The locked build reproduced both artifacts.
Release preflight also rejects all twelve one-byte reductions, all
twelve undersized site lists, all twelve strict requests and fourteen
independent changes to private copies of the images.

Both timed methods reconstruct the twelve graphs and evaluate 65,536
caller layouts per slot. Costs of 128–624 bytes per site are synthetic
timing inputs. Every answer is checked against an independent threshold.
All 64 alternating-order pairs across four launches had matching
checksums. The summary won 64/64 pairs on this shared arm64 host.

| Method | Median ms per 786,432 requests | Range ms | Total ms |
| --- | ---: | ---: | ---: |
| Rescan claims | 15 | 13–66 | 1,135 |
| Reuse checked peak | 1 | 1–5 | 105 |

The timer reports whole milliseconds. The aggregate speedup was 10.81×
for these repeated requests. Neither the synthetic costs nor the
timings measure live syscall behavior.

Five negative proof controls each produced `K0201`. To reproduce on
macOS, alter a fresh scratch copy only.

```sh
mut="$out/path-negative";mkdir -p "$mut";cp -R "$lib"/{src,Kamotsu.toml} "$mut/"
sed -i '' -e 's/let held = b\[0\] - (b\[i\] - p\[i\].depth)/let held = p[i].depth/' -e 's/c\[j\].target != t\[j\].target/false/' -e 's/let need = t\[j\].held + c\[j\].bytes/let need = c[j].bytes/' -e 's/s.target != entry/false/' "$mut/src/paths.mkt"
sed -i '' 's/ + extra <= room/ + extra < room/' "$mut/src/paths.proof.mkt"
for item in paths::present paths::fits paths::summarize paths::bind paths::all_paths;do
    if kamotsu --package "$mut" prove --native-proofs --item "$item" > "$mut/$item.log" 2>&1; then echo unexpected "$item";exit 1;fi
    grep -F 'error[K0201]' "$mut/$item.log" |cut -c1-94
done
```
