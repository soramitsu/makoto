# Stack budgets at XNU syscall handlers

This example starts at the selected `sysent` function's entry on the
kernel stack. The [native reader](src/image.mkt) checks a particular
macOS arm64e kernel on disk. It never calls a kernel function or
changes the installed image. The [checker](src/dispatch.mkt) and
[proof](src/dispatch.proof.mkt) work on normalized stack operations.

Four handler bodies close with no unexpanded calls. The remaining
twelve give conditional bounds. In particular, the lock and memory
advice results alone cannot establish a stack bound for the entire
system allocator.

[Guarded routes](../learn-stack-routes/README.md) now check twenty
cases across these twelve slots, including transfers into and back
from the matching pthread component. [The identity proof](../learn-stack-identity/README.md)
also covers ordinary returns and prefixes up to diagnostics for
slots 24, 25, 43 and 47. For larger graphs with every branch retained,
see [the site bounds](../learn-stack-routes/paths/README.md) and
[the recursive diagnostic path](../learn-stack-diagnostics/README.md).
The results below apply to the original, smaller projections.

## Results on the pinned image

| Slot | Handler | Rows | Visible bytes | Unresolved direct sites | Unresolved indirect sites | Linked calls |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 20 | getpid | 11 | 0 | 0 | 0 | 0 |
| 39 | getppid | 5 | 0 | 0 | 0 | 0 |
| 81 | getpgrp | 5 | 0 | 0 | 0 | 0 |
| 327 | issetugid | 6 | 0 | 0 | 0 | 0 |
| 24, 25, 43, 47 | getuid, geteuid, getegid, getgid, each | 50 | 48 | 2 | 0 | 1 |
| 89 | getdtablesize | 51 | 64 | 2 | 0 | 1 |
| 75 | madvise | 292 | 448 | 7 | 0 | 3 |
| 179 | kdebug_trace64 | 367 | 176 | 13 | 0 | 1 |
| 312 | psynch_cvclrprepost | 22 | 32 | 0 | 1 | 0 |
| 372 | thread_selfid | 7 | 0 | 0 | 1 | 0 |
| 515 | ulock_wait | 502 | 256 | 30 | 0 | 1 |
| 544 | ulock_wait2 | 484 | 192 | 30 | 0 | 0 |
| 516 | ulock_wake | 222 | 176 | 19 | 0 | 1 |

Visible bytes measure the peak additional SP displacement in the
included bodies. Zero can mean a frameless leaf or an unresolved
tail transfer. Use the site counts and strict check to distinguish
these cases. The `madvise` graph includes 12 synthetic branch rows
for the range-guarded jump table. The `ulock_wait` graph includes
the full `ulock_wait2` body, so rows overlap across queries.

## Using the checker

```makoto
// image_bytes is a borrowed slice of the pinned kernel.
let strict = image::check(&image_bytes,39,true,0);
let wait = image::check(&image_bytes,515,false,4096);
let refused = image::check(&image_bytes,515,true,4096);
strict[0] == 39 && strict[2] == 0 && wait[2] == 4352 && refused[0] == 0
```

`image::check` returns six words. They are the slot, normalized row
count, budget, direct and indirect unresolved site counts and linked
call count. A zero first word means rejection. Strict mode rejects
every unresolved site even with a large allowance. The non-strict
query above checks the 256-byte path with 4,096 more bytes available
at any open site. That allowance is an example input. It must cover
every nested frame, including reentry. The query adds the same
allowance to every body budget, including leaves, and rejects values
above 65,536. Use zero to recover the visible column.

`image::batch` returns the sixteen reports in increasing entry-address
order. The fast path validates the sorted ranges once per immutable
input borrow. It still checks each dispatch record, stamped body,
branch, frame interval and stack budget. The reference repeats the
range scan per slot. All component comparisons run inside the timed
region. There is no cache shared across files or calls.

## What is proved

[`dispatch::admit`](src/dispatch.spec.mkt) checks the graph, site marks,
open-site allowances, bytes already live at entry and usable stack
capacity. Every local branch must meet at the same depth. Linked
calls begin at depth zero in a smaller budget. Returning edges restore
the frame. A nested supervisor transfer or debug trap cannot close a
kernel path. [`dispatch::inside`](src/dispatch.proof.mkt) establishes
for every matched trace prefix, including repeated visits to loop
bodies, that

```text
live <= live + current displacement + active external use <= capacity
```

On a root return, displacement is zero. This uses the
[endpoint theorem](../learn-stack-walk/src/ports.proof.mkt).
A returning unresolved call must restore SP. An unresolved tail
transfer occurs at zero depth, and an unresolved terminal call must
not resume in the current body. All three remain open. A compiler
continuation passed to a scheduler is outside the linked graph.

For each of the four strict results, `wrapper` also checks a separate
user projection with `ports::pair`. It includes the errno path and
the cached fast path for getpid. Each wrapper needs at most 16 user
bytes. The [separate-stack theorem](../learn-stack-walk/src/ports.proof.mkt)
preserves the user SP and saved link at the supervisor call. The
user and kernel budgets belong to distinct stacks. The wrapper
projections come from the arm64e `libsystem_kernel` listing with UUID
`F70DBC7E-C99B-3321-BE30-BEC88573C2C2` and SHA-256
`5ec1025845baaee48103c2ed14713653cd99922ae950d400609588f66ff5da2f`.
The caller must check this listing separately.

### Image and proof boundary

The reviewed artifact is `xnu-13432.61.2~6/RELEASE_ARM64_T6020`, UUID
`B428F500-28A5-38B4-A2B2-5C50DEAA7EA9`. The reader checks size, Mach-O
header fields, UUID, the function-start command, the selected 24-byte
records starting at file offset 2,265,672 and the two adjacent function
boundaries of each body. It checks the chained rebase fields and reads
the raw instruction words. The slots were cross-checked with the SDK
and Apple's [syscall table](https://raw.githubusercontent.com/apple-oss-distributions/xnu/main/bsd/kern/syscalls.master)
and [sysent layout](https://raw.githubusercontent.com/apple-oss-distributions/xnu/main/bsd/sys/sysent.h).
The current upstream tree is a reference for interpreting the ABI.
The binary profile is specific to the recorded build.

The whole-file digest below is a required external precondition.
The reader's per-body rolling stamps only detect drift. Other builds
require their own review. The decoder recognizes the control transfers
and SP operations in these bodies. It uses reviewed straight-line
classifications, frame pointer relations and the switch-index guard.
The checker verifies the proposed normalized graph and frame depths.
The correspondence of machine instructions to rows, function bindings,
authenticated targets and the mapping of a user call to its kernel
entry remain assumptions.

This evidence excludes exception vectors, dispatch and return glue,
preexisting kernel frames, asynchronous faults and interrupts, stack
switches, dynamically installed callbacks, live stack mappings and
unexpanded callees. Account for live bytes separately. A proof of
whole-system stack safety would also need bounds for these paths.
See the [earlier user analysis](../learn-stack-walk/transfers/README.md)
and [external callback example](../learn-stack-plugins/external/README.md).

## Reproduce

Run from the Makoto checkout with the 0.2 tools on PATH. The source
tests are portable. Only the image benchmark needs this particular
macOS installation.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
for part in learn-stack-bound learn-stack-walk learn-stack-kernel learn-stack-kernel/bench; do
    mkdir -p "$out/$part"
    cp -R "examples/$part/src" "examples/$part/Kamotsu.toml" "$out/$part/"
done
lib="$out/learn-stack-kernel"
b="$lib/bench"
kamotsu --package "$lib" fmt --check
kamotsu --package "$b" fmt --check
kamotsu --package "$lib" proof-coverage --report "$out/kernel.json"
kamotsu --package "$lib" test --native --sanitize --coverage-report "$out/kernel.info"
kamotsu --package "$b" test --native --sanitize --coverage-report "$out/driver.info"
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/kernelbench"
printf '%s\n' '[capabilities]' 'allow = ["env","fs","io","alloc","time"]' > "$out/policy.toml"
kamotsu --package "$b" verify --policy "$out/policy.toml" --unreviewed "$bin.ofuda" "$bin"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/release.sha256"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
shasum -a 256 -c "$out/release.sha256"

kernel=/System/Library/Kernels/kernel.release.t6020
dyld_info -arch arm64e -uuid -disassemble /usr/lib/system/libsystem_kernel.dylib > "$out/user.txt"
printf '%s  %s\n' 5ec1025845baaee48103c2ed14713653cd99922ae950d400609588f66ff5da2f "$out/user.txt" | shasum -a 256 -c -
printf '%s  %s\n' 94d455e337f6f47d76a198e6961b097403f7a795cb8ab4ce2107ca8e2c7e49dc "$kernel" | shasum -a 256 -c -
"$bin" "$kernel"
for run in 1 2 3 4; do
    (ulimit -s 512 && "$bin" "$kernel") > "$out/pairs-$run"
done
```

The [native benchmark](bench/src/main.mkt) perturbs ten bytes one at
a time in memory, covering identity, metadata, dispatch, jump table,
helper code and callback sites. Each change must be rejected before
the original byte is restored. It also checks unknown slots, excessive
charges, strict outcomes, the 4,096-byte allowance and visible budgets.

## Local evidence and performance

On an Apple M2 Ultra the library replayed all 2,821 obligations.
All 142 library and 143 driver examples and tests agreed in the
interpreter, checked native execution, ASan and TSan. These counts
overlap. Portable tests covered 215 of 440 library lines and 17 of
153 driver lines. The release benchmark exercises image-specific
paths separately from that counter. Two scratch proof changes failed
replay. One required strict
headroom even at an exact fit. The other dropped the caller's live
bytes from the budget comparison. To replay both failures on disposable
macOS copies, keep the variables from the previous block.

```sh
mut="$out/negative"
mkdir -p "$mut"
cp -R "$lib/src" "$lib/Kamotsu.toml" "$mut/"
sed -i '' 's/extra <= capacity_bytes/extra < capacity_bytes/' "$mut/src/dispatch.proof.mkt"
if kamotsu --package "$mut" prove --native-proofs --item dispatch::inside > "$out/fit.log" 2>&1; then exit 1; fi
grep -F 'error[K0201]' "$out/fit.log"
cp "$lib/src/dispatch.proof.mkt" "$mut/src/"
sed -i '' 's/b\[0\] > capacity_bytes - live/b[0] > capacity_bytes/' "$mut/src/dispatch.mkt"
if kamotsu --package "$mut" prove --native-proofs --item dispatch::admit > "$out/live.log" 2>&1; then exit 1; fi
grep -F 'error[K0201]' "$out/live.log"
```

The unreviewed S0 benchmark release verified independently with
2,917 accepted witnesses, no evidence cache and no proof search during
verification. The locked rebuild matched both files byte for byte.

```text
54a6af4dc883448462eb2a7d3cd7ad92ac0b1acf7feea0e517f3f9641d53b8da  kernelbench
fd270b1a7b1fa80795c307f7c41666f30f7e4a2332f63959980af9c62521abec  kernelbench.ofuda
```

I ran the five-launch sequence above twice, before and after source
formatting. The executable bytes were identical. Eight launches used
a 512 KiB process stack limit. Each timed batch checked all 16 entries
128 times. All 80 pairs agreed on every reported value and returned
checksum `10577144314304261120`.

| Pairs | Separate median | Shared median | Median paired ratio | Shared wins |
| --- | ---: | ---: | ---: | ---: |
| First 40 | 643.5 ms | 65.5 ms | 8.83× | 40 |
| Second 40 | 1,030.5 ms | 69.5 ms | 15.05× | 39 |
| All 80 | 784 ms | 68.5 ms | 9.66× | 79 |

Host contention was substantial. These figures measure the cost of
checking the image, independent of the speed of the syscalls.
