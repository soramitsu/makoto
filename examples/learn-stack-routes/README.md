# Stack bounds for twelve more XNU handlers

The [earlier whole-handler check](../learn-stack-kernel/README.md)
leaves calls open in twelve slots. This native Makoto package checks
twenty sets of paths through those slots. It follows calls into the
pthread component of the matching boot collection and back into XNU.
The bounds apply to the **specified routes**, from the selected handler
entry. No space is granted to an unknown callee. Selecting the same
bodies without the branch guards fails in all twenty cases.

For **all branches**, use [`routes::explore`](paths/README.md).
It exports a larger graph and a checked list of transfers that
still need bounds. [The diagnostic example](../learn-stack-diagnostics/README.md)
follows both failure calls in each identity handler and proves
why unrestricted reentry precludes a fixed bound in that model.

Use [`routes::audit`](src/routes.spec.mkt) to check observations, the
two immutable input images and the caller's stack budget together.
On success it exports the checked graph and returns a positive mode
number. A zero result rejects the request. Ignore both output arrays
after any rejection. The [driver](bench/src/main.mkt) exercises all
modes using illustrative observations and the actual on-disk images.

```makoto
use frames::Op;
use guard::Evidence;

// k and boot are borrowed byte slices authenticated by the caller.
// Try slot 75 with zero length, advice 7, 128 bytes already live.
let mut p = [Op { kind: 6, arg: 0, depth: 0 }; 2048];
let mut b = [0usize; 2048];
let e = Evidence::Advice(0, 7);
let mode = routes::audit(&k, &boot, 75, e, 64, 128, 192, &mut p, &mut b);
if mode == 0 { return false; }
// Same images, route and observations. Test a different caller.
routes::fits(b[0], 256, 320)
```

The two workspaces have equal lengths. 2,048 entries suffice for
the largest plan, including unreached rows. Smaller slices work if
all listed bodies fit. Reusing the buffers for another call is safe.
Keep a successful graph unchanged while using its certificate.

## Checked cases

Bytes are peak allowances **in addition** to the stack already live at
handler entry. Columns count distinct reachable normalized rows and
linked transfer sites, including tail transfers. A slash separates
`ulock_wait` from `ulock_wait2`. All figures use the same reviewed
T6020 images.

| Slot | Handler | Mode | Path | Rows | Transfers | Bytes |
| ---: | --- | ---: | --- | ---: | ---: | ---: |
| 24, 25, 43, 47 | getuid, geteuid, getegid, getgid | 14 | Valid ownership, each | 47 | 1 | 48 |
| 75 | madvise | 1 | Zero length | 128 | 1 | 64 |
| 75 | madvise | 2 | Unsupported selector | 43 | 0 | 64 |
| 89 | getdtablesize | 3 | No preemption call | 48 | 1 | 64 |
| 89 | getdtablesize | 4 | Deferred or cleared request | 65 | 2 | 96 |
| 179 | kdebug_trace64 | 5 | Disabled or excluded class | 12 | 0 | 0 |
| 179 | kdebug_trace64 | 6 | Filtered with hook off | 58 | 1 | 176 |
| 312 | psynch_cvclrprepost | 8 | Shared lookup, page rejected | 286 | 9 | 896 |
| 372 | thread_selfid | 7 | Registered provider, ordinary return | 37 | 5 | 32 |
| 515 / 544 | ulock_wait / ulock_wait2 | 9 | Argument rejection | 96 / 78 | 1 / 0 | 256 / 192 |
| 515 / 544 | ulock_wait / ulock_wait2 | 10 | Shared page rejected | 233 / 215 | 3 / 2 | 880 / 816 |
| 515 / 544 | ulock_wait / ulock_wait2 | 11 | Compare before sleeping | 256 / 238 | 5 / 4 | 400 / 336 |
| 516 | ulock_wake | 12 | Null address | 56 | 1 | 176 |
| 516 | ulock_wake | 13 | Shared page rejected | 205 | 3 | 800 |

The budgets include space for both branches at every retained
conditional. Some paths are infeasible for an individual observation.
Every positive budget failed at one byte less. This checks tightness
of the certificate for the projection. A particular execution might
use less.

## Evidence needed at entry and at later reads

[`guard::select`](src/guard.spec.mkt) and `routes::audit` specify the
conditions for each successful result. Supply actual observed values,
including the values at any rereads. Fields that represent comparisons
must describe the exact operands from this invocation.

* `Owner` uses nonwrapping placement in `[low, high)`, a low-word
  product residue below the reciprocal, a ten-bit tag equal to three
  and matching owner and nonzero current thread. For the residue,
  multiply the distance to the end of the 16 KiB page by the factor
  and retain the low 32 bits. [The companion proof](../learn-stack-identity/README.md)
  checks this arithmetic from a placement witness and separately
  covers every modeled ordinary return and prefixes up to diagnostics.
* `Advice` takes byte length and unsigned selector. Zero length gives
  mode 1, covering the twelve-way table and the zero-size helper.
  A nonempty request needs a selector above 11.
* `Descriptor` requires a stable preemption level below the maximum
  `u32` before increment. A nonzero initial level or a clear pending
  bit suffices. Otherwise the helper requires masked interrupts or a
  clear bit on recheck.
* `Trace` uses the initial enable word and high class byte. Disabled
  or class 7 skips tracing. In the slower case the active word or
  second enable read must be zero and the hook bit must be clear.
* `Thread` requires a nonzero current thread and valid nonzero
  output storage. `Prepost` requires `flags & 0x30 == 0x10`, the
  ownership check and the failed one-byte page query described below.
* `Wait` uses the raw operation and address. Mode 9 requires an
  operation at most 255 and a null address, a non-word-aligned
  address or a selector outside 1, 2, 3, 5 and 6. `Wake` accepts
  the early null-address exit. The shared cases use raw operation
  3 or 6 and the page rejection condition.
* `Mismatch` is specific to raw operation `0x40002`. It requires
  a nonzero word-aligned address below 2^55 and a loaded 32-bit
  value unequal to the expected word. The canonical four-byte
  destination fits inside the kernel bounds and its start lies
  outside the zone interval. Establish the ordinary, present,
  unchanged mapping, valid pointer authentication and nonfaulting
  load separately. The helper may also return an error before
  comparison. The selected branch avoids sleeping in either case.
* The shared page query covers a thread override of `0xffffffff`
  or an override and map shift of 14 with an address in the last
  16 KiB of the unsigned address space. The one-byte range wraps
  or rounds out of range. Supply the address used by the query,
  including the condition-variable address for prepost.

## What the certificate establishes

1. The [reader](src/routes.mkt) checks the selected `sysent` record,
   stamped ranges and relevant bindings. The `madvise` indirect jump
   expands to the twelve actual table entries. The pthread slots check
   both registration routines, the component UUID, table entries at
   offsets `0x68` and `0xa8`, authenticated stubs and their imports,
   and four callbacks through the kernel registration table.
2. An iterative worklist follows branches, calls and tail transfers.
   `force` records which successor to retain at each guarded branch.
   Other conditional edges retain both successors. The checker rejects
   an unbound target, unsupported transfer, conflicting join or
   unprocessed reachable placeholder. Unreached rows are isolated
   returns. [`flow::certify`](../learn-stack-bound/src/flow.spec.mkt)
   checks both successors of every remaining conditional, saved and
   restored depths, recorded access extents and nested call allowances.
3. A successful `audit` establishes the slot and mode relationship,
   the observation predicates, all three graph conditions and
   `live + cap <= room` in mathematical integers. It checks the
   caller's actual output slices, including spare space.
   [`routes::reusable`](src/routes.proof.mkt) proves for **every
   matched finite prefix** that `live <= live + used <= room`.
   A root return restores the original stack depth. The same proof
   works for a different caller after `routes::fits` checks the new
   capacity. It makes no termination claim.
4. [The arithmetic lemmas](src/guard.proof.mkt) cover the aligned
   frame, page rounding, preemption level and comparison. The page
   query saves 96 bytes, subtracts 480 more and aligns down to 64.
   At a 16-byte-aligned entry this adds at most 48 bytes of padding.
   The graph reserves 624 bytes and releases the same allowance when
   restoring SP through FP. For example, the prepost bound is
   `32 + 80 + 160 + 624 = 896`. Actual displacement while aligned
   may be smaller.

Use `routes::inspect` to study a chosen template. Its result is
`[reached, budget, linked_sites, guarded_branches, returns]`, with
zero reached rows on failure. Supplying the mode directly bypasses
observation checks. `routes::unguarded` keeps the same plan and
disables every branch reduction. It tests whether that plan is
already sufficient.

### Proof boundary

The correspondence between machine code and the normalized rows is
reviewed manually. This includes the meaning of noncontrol instructions,
register and memory effects, alignment abstraction, flags, jump-table
range and implication from observations to the chosen edges. The
rolling stamps detect changes to the reviewed ranges. Check the two
complete file hashes separately. Deployment also needs the actual
bindings, stable relevant reads, valid memory, successful authentication,
sufficient usable stack at entry and evidence that fault handling and
asynchronous transfers cannot invalidate the modeled trace. The file
reader observes no running kernel state.

The unrestricted twelve handler graphs still have open edges. These
include diagnostics, real preemption, tracing callbacks, successful VM
lookups, lock queues, sleeps and scheduler continuations. Exceptions,
interrupts and entry glue need their own bounds. No result here proves
the entire system allocator or the live kernel stack safe.

## Reproduce

Run from the repository root with the 0.2 tools on PATH. Portable
tests and proof replay require no Apple image. The shell stages
sources and invokes the existing tools. The checker, tests and both
benchmark methods are native Makoto.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
for part in learn-stack-bound learn-stack-routes learn-stack-routes/bench; do
    mkdir -p "$out/$part"
    cp -R "examples/$part/src" "examples/$part/Kamotsu.toml" "$out/$part/"
done
lib="$out/learn-stack-routes"
b="$lib/bench"
for pkg in "$lib" "$b"; do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/report.json"
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info"
done
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/routebench"
printf '%s\n' '[capabilities]' 'allow = ["env","fs","io","alloc","time"]' > "$out/read.toml"
kamotsu --package "$b" verify --policy "$out/read.toml" --unreviewed "$bin.ofuda" "$bin"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/release.sha256"
kamotsu --package "$b" build --locked --release --native-proofs --unreviewed
shasum -a 256 -c "$out/release.sha256"
```

The image benchmark needs the exact pair below. The reviewed kernel
is `xnu-13432.61.2~6/RELEASE_ARM64_T6020` with UUID
`B428F500-28A5-38B4-A2B2-5C50DEAA7EA9`. The decoded boot collection
has UUID `3C911344-1B9A-445F-7270-9200E1CCCBBE` and contains
`com.apple.kec.pthread`, UUID `6AFDDEE3-4872-39AA-B83E-5DDC44B70E11`.
No Apple binary is distributed here.

Use these zsh commands only for the reviewed container layout. They
read the ordinary compressed payload from an existing local file
and write a temporary copy. If multiple collections are present,
use the matching one. A different image needs fresh review.

```zsh
kernel=/System/Library/Kernels/kernel.release.t6020
kc=(/System/Volumes/Preboot/*/boot/*/System/Library/Caches/com.apple.kernelcaches/kernelcache(N))
test "${#kc[@]}" -eq 1
test "$(stat -f %z "$kc[1]")" -eq 33655993
head -c $((68 + 0x2016f82)) "$kc[1]" | tail -c +69 > "$out/payload.lzfse"
compression_tool -decode -a lzfse -i "$out/payload.lzfse" -o "$out/boot.macho"
echo "94d455e337f6f47d76a198e6961b097403f7a795cb8ab4ce2107ca8e2c7e49dc  $kernel" | shasum -a 256 -c
echo "354f649fa818b7c30b450a6702e83c4b50902743349e9ad1b95df20c30526efe  $out/boot.macho" | shasum -a 256 -c
for n in {0..15}; do
    (ulimit -s 512 && "$bin" "$kernel" "$out/boot.macho") > "$out/results-$n"
done
```

## Regression checks

All 2,358 library obligations replayed. Including dependencies, all
136 library and 137 driver examples and tests agreed across interpreter,
native, ASan and TSan runs. Portable coverage was 434/931 library lines
and 51/242 driver lines. The image checks run separately in the release
driver. Independent verification regenerated and accepted all 2,520
release obligations without search or cache under `makoto-linear/4`.
The locked rebuild reproduced both S0 artifacts byte for byte.

Before timing, each launch rejects ten modified image bytes in separate
trials, mismatched evidence families, insufficient caller capacity and
all unguarded plans even at 65,536 bytes. It also checks the one-byte
reductions and the zero-byte case. All modifications use private memory.
Three negative proof checks produced open obligations (`K0201`).

```sh
mut="$out/negative"
mkdir -p "$mut"
cp -R "$lib/src" "$lib/Kamotsu.toml" "$mut/"
sed -i '' 's/live + frames::used(p, h, n) <= room/live + frames::used(p, h, n) < room/' "$mut/src/routes.proof.mkt"
sed -i '' 's/<= 624/<= 623/' "$mut/src/guard.proof.mkt"
sed -i '' 's/x != (y as usize)/x == (y as usize)/' "$mut/src/guard.mkt"
for item in routes::reusable guard::aligned guard::select; do
    if kamotsu --package "$mut" prove --native-proofs --item "$item" > "$mut/$item.log" 2>&1; then
        exit 1
    fi
    grep -F 'error[K0201]' "$mut/$item.log"
done
```

## Native benchmark

Each timed batch checks 16 rounds of twenty cases and twelve caller
layouts per case. Six layouts fit and six exceed capacity. Fresh
reconstruction checks 3,840 graphs. Reuse checks 320 and applies
`routes::fits` to the same 3,840 caller requests. Both methods include
the graph work inside the timer. Loading the two files and running
the preflight controls happen before timing. The report-only and
export workloads have separate checksums.

Across sixteen launches with a 512 KiB process stack, all 384
alternating-order pairs matched. Values below total the wall
milliseconds over 192 pairs per workload on the shared arm64 host.
The exported graph includes the typed evidence checks and full output
slice validation.

| Workload | Rebuild every time | Reuse within group | Reuse wins | Ties |
| --- | ---: | ---: | ---: | ---: |
| Inspect a route | 6,012 ms | 605 ms | 192 | 0 |
| Export a checked graph | 8,281 ms | 827 ms | 192 | 0 |

Individual reuse samples ranged from 1 to 15 ms under load.
The reproducible work reduction is twelvefold. These timings measure
the checker. They say nothing about syscall speed or live kernel stack
availability.
