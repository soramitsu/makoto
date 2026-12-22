# Boxed visitor stack use inside the system allocator

`syscli` extends the [visitor frame check](../learn-stack-bound/README.md)
through the installed macOS allocator's entry points, dispatch routines
and selected Nano and XZone implementations. **The installed allocator
still has unresolved paths.** An unconditional stack limit for it would
require evidence for the runtime choice of allocator, callbacks, slow
paths and exceptional transfers.

For the checked release of the [consuming visitor](../learn-stack-drain/README.md),
the stack used from its entry through a decoded `free` path is bounded
independently of tree height. The figures below are conditional on the
selected dispatch and cover paths that stay within the decoded routines.
They also bound the visible frames at any transfer out of those routines.

| Dispatch assumption | Operation | Routines | Instructions | Peak bytes | Live bytes at an open site | Calls / tails / terminals | Visitor including visible free frames |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Nano v2 | malloc | 4 | 339 | 32 | 32 | 2 / 3 / 2 | |
| Nano v2 | free | 4 | 253 | 64 | 64 | 1 / 4 / 4 | 160 B |
| XZone | malloc | 5 | 493 | 48 | 0 | 0 / 12 / 2 | |
| XZone | free | 6 | 964 | 128 | 128 | 6 / 12 / 17 | 224 B |
| XZone TC | malloc | 5 | 463 | 48 | 0 | 0 / 11 / 2 | |
| XZone TC | free | 5 | 347 | 112 | 112 | 2 / 6 / 5 | 208 B |
| XZone PAC | malloc | 5 | 403 | 48 | 0 | 0 / 8 / 2 | |
| XZone PAC | free | 4 | 362 | 112 | 112 | 2 / 6 / 7 | 208 B |
| XZone TC + PAC | malloc | 5 | 473 | 48 | 0 | 0 / 12 / 2 | |
| XZone TC + PAC | free | 5 | 381 | 112 | 112 | 2 / 6 / 5 | 208 B |

TC and PAC are the thread-cache and pointer-authentication variants.
The visitor consumes an existing tree. `malloc` rows start at the
allocator entry and do not include a tree constructor. For the cost of
both allocation and final shutdown see the [heap benchmark](../learn-stack-reuse/heap/README.md).

[The nested call checker](../learn-stack-walk/README.md) follows callback target sets, slow paths and matched returns inside the system allocator.

## How to interpret a limit

The visitor's own frame uses 96 bytes. The empty-child destructor
adds 32 bytes. The separate alignment-eight runtime release path
tail-branches to `_free` with 96 bytes still live. For a zone with
decoded peak `P`, maximum live displacement `L` at an open site and a
separately established allowance `H` for everything below such a site,
the composed bound in bytes is

```text
max(128, 96 + P, 96 + L + H)
```

The last term applies only at open sites. For instance, the Nano
case gives 160 bytes on a path with no open transfers and requires room for
160 + H bytes if a transfer goes outside the decoded routines. Stack
usage does not add up across sequential releases. An open site with
zero live bytes can still call a function that uses stack.

- [`route::check`](src/route.mkt) validates proposed SP displacements
  for both successors of each conditional branch, tail transfers,
  releases, returns and open sites. It rejects mismatched joins,
  nonzero returns and arithmetic overflow. Strict mode rejects every
  open site, including traps.
- [`route::bound`](src/route.proof.mkt) reconstructs the displacement
  of any finite execution prefix by adding the stack adjustments. Its
  induction covers arbitrarily many loop iterations, bounds the stack
  at a transfer and proves a zero net change on return.
- [`deallocation`](cli/src/main.proof.mkt) uses both that induction and
  `frames::trace_bound` on a visitor prefix ending at a call. It covers
  the visitor, a system trace and an arbitrary prefix inside a further
  callee subject to its explicit bound. [`route::compose`](src/route.mkt)
  returns `None` for an open graph without a supplied bound or on
  overflow. `route::visible` reports only the first two terms and the
  live displacement at an open site.
- [The reader](src/image.mkt) checks symbol uniqueness in the text
  section, consecutive addresses within a body and in-range branch
  destinations. It follows selected direct tails by work queue. A
  conditional report also needs a control-flow walk to a return inside
  the selected zone without crossing any open site. This prevents a
  dispatcher-only null check from satisfying that test. It establishes
  structural reachability only. A path may still have infeasible guards.

## What remains trusted

The proofs operate on the normalized instructions. The image, symbol
mapping, disassembler, correspondence of the listings to the loaded
code, decoder, choice of labels and report extraction remain trusted.
The specific release uses the S0 ownership lowering and empty-link
layout described in the [frame check](../learn-stack-bound/README.md).
Its reported generated peak equals the caller frame plus the 32-byte
destructor. Recheck that layout after rebuilding. This is an SP
displacement result. It does not prove termination, validate every
memory access, bound scheduler or signal frames, or cover other builds.

`--routes` assigns specific indirect branches in `__malloc_zone_malloc`
and `__free` to the named variants. Each assignment is an explicit
hypothesis. No attempt is made to infer which allocator a running
process uses. Other indirect tails, unexpanded calls, instrumentation
and unexpanded slow paths remain open. Calls that return must preserve
the entry SP under the ABI. A trap and the diagnostic
`_malloc_fatal_pointer_was_not_allocated` are treated as open terminal
transfers. The latter relies on the observed nonreturning body ending
in `brk`. No finite allowance is assigned to either one.

Default mode makes **no** indirect dispatch assumptions. It accepts
only if both roots are closed. Here it returned status 1 and empty
output. A synthetic closed allocation/release pair returned `0 32`
bytes and a mismatched restoration was rejected. A malformed or
unsupported image can also yield status 1. The reader handles the
observed Apple arm64e listing format, up to 8 MiB, 32 symbol slots
and 2,048 instructions per linked graph.

## Reproduce on macOS arm64

Use the installed Makoto 0.2 tools with the native proof profile. Set
`OWNED` to the verified `stackdrainbench` release from the visitor guide.
The measured binary had SHA-256
`d73072ab05fecdd328b12b2008612542f6381771d06511b21cd406f8b9e9877d`.
The system image on this host had UUID
`37623B3E-A3F4-33C0-94CD-523965B9906A` and the exact input listing
had SHA-256 `a9a16b0a2b48354f3e77b85d0fa5339bebbd09ae7d2b7600d990458834d6c074`.
The checker reads the supplied listing. It does not authenticate it.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
for part in learn-stack-bound learn-system-stack learn-system-stack/cli learn-system-stack/bench; do
    mkdir -p "$out/$part"
    cp -R "examples/$part/src" "examples/$part/Kamotsu.toml" "$out/$part/"
done
lib="$out/learn-system-stack"
kamotsu --package "$lib" check
kamotsu --package "$lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$lib" test --native --sanitize
printf '%s\n' '[capabilities]' 'allow = ["env","fs","io","alloc"]' > "$lib/cli/Kotowari.toml"
printf '%s\n' '[capabilities]' 'allow = ["env","fs","io","alloc","time"]' > "$lib/bench/Kotowari.toml"
for sub in cli bench; do
    b="$lib/$sub"
    exe="$b/target/release/sys$sub"
    kamotsu --package "$b" build --release --native-proofs --unreviewed
    kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$exe.ofuda" "$exe"
    shasum -a 256 "$exe" "$exe.ofuda" > "$out/$sub.sha256"
    kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
    shasum -a 256 -c "$out/$sub.sha256"
done
dyld_info -uuid -disassemble /usr/lib/system/libsystem_malloc.dylib > "$out/malloc.txt"
otool -tv "$OWNED" > "$out/owned.txt"
shasum -a 256 "$OWNED" "$out/malloc.txt"
tool="$lib/cli/target/release/syscli"
if "$tool" "$out/malloc.txt" > "$out/strict"; then
    cat "$out/strict"
else
    test "$?" -eq 1
    test ! -s "$out/strict"
fi
"$tool" "$out/malloc.txt" --routes "$out/owned.txt" _mk_fn29
(ulimit -s 512; "$lib/bench/target/release/sysbench" "$out/malloc.txt")
```

## Checks and timings

The library replayed 542/542 obligations. All 45 tests agreed in
the interpreter, checked native, ASan and TSan runs. In scratch
copies the proof checker rejected relaxing the gate check, allowing
a nonzero return displacement, dropping the caller from the live
bound and dropping the live depth from the callee budget. The CLI
and benchmark had 1,794 and 589 independently replayed goals. Locked
rebuilds reproduced the executable and Ofuda bytes for both.

[`sysbench`](bench/src/main.mkt) reads the system listing outside the
timed region. It measures reconstructing all ten reports with either
ten symbol scans or one shared scan. Both paths still decode, link
and check each graph. Every timed iteration compares all 80 fields
to the reference. Three runs of 16 alternating pairs at four report
matrices per batch yielded 48 matching checksums. Sharing the scan
won 48/48 pairs. Median batch times were 88.5 ms with separate scans
and 9.5 ms with a shared scan. The median paired speedup was 10.68×.
The machine was busy, with shared batches ranging from 6 to 37 ms.
These timings measure verification work, separate from tree inference.
