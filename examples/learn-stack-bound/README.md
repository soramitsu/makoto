# Check the visitor's native stack frames

This package checks stack-pointer displacement for the generated
macOS ARM64 code of the [reusable box pool](../learn-stack-reuse/README.md),
[arena](../learn-stack-arena/README.md),
[indexed](../learn-stack-visitors/README.md) and
[boxed](../learn-stack-drain/README.md) visitors. It uses the
existing Makoto 0.2 compiler. The checker, listing reader, CLI, tests
and benchmark are all Makoto.

| Measured routine | Own frame | Deepest nested generated frame chain |
| --- | ---: | ---: |
| Pooled parent allocation, scoring of two supplied subtrees and reclamation, `_mk_fn12` | 16 B | 16 B |
| Repeated pooled tree construction, scoring and reclamation, `_mk_fn9` | 112 B | 112 B |
| Arena allocation, scoring, scrub and release, `_mk_fn17` | 112 B | 160 B |
| Arena traversal helper, `_mk_fn40` | 48 B | 48 B |
| Indexed stack traversal, `_mk_fn28` | 64 B | 64 B |
| Indexed path traversal, `_mk_fn29` | 112 B | 176 B |
| Indexed dispatch, `_mk_fn8` | 80 B | 256 B |
| Empty-link box destructor, `_mk_drop_mk_s0` | 32 B | 32 B |
| Owned scoring visitor, `_mk_fn29` | 96 B | 128 B |

Each executable has its own symbol table. The indexed
`_mk_fn29` includes the optimized streaming loop and can hand the
ordinary compact traversal to `_mk_fn28`. The dispatch bound covers
all five choices including their scratch cleanup. The boxed
`_mk_fn29` includes scoring and the disposal loops reached on cutoff
and completion. The separate cleanup-only benchmark inlines its
caller and is outside that entry point.

For a conditional analysis through the macOS system allocator, see [the system stack checker](../learn-system-stack/README.md).

## Include the allocator and every callee

Use `framecli <listing> <entry> --closed` to follow direct calls from
the chosen routine. The reader queues each reachable function, maps
its local branches and calls to global instruction numbers, and
propagates stack depths along both successors of each conditional
branch. It proposes budgets from the leaves up. It rejects unresolved
calls, indirect branches, call cycles and inconsistent depths. A
frameless leaf can have a zero budget.

The independent [`flow::certify` check](src/flow.mkt) takes the linked
graph and proposed budgets. It checks that the frame is released on
return or tail transfer, every callee starts at zero relative depth,
and the caller has room for the callee at the live depth of the call.
An ordinary call requires a strictly smaller budget. A tail transfer
can reuse the current budget after restoring the entry SP.

[`flow::bound`](src/flow.proof.mkt) proves a bound for any finite
execution prefix, including the instructions inside callees. A second
trace records the one-based position of the active call. A step into
a callee records the position of that call. A return goes to its
successor and restores the previous link. The induction applies again
at the shorter prefix ending at the saved call. This proves the
displacement on return from the callee, even with nested calls. A
return from the root has zero net displacement.

On the measured arena release, `--closed` accepts two routines and
521 instructions, including capacity failure, successful reservation,
node writes, traversal, scratch cleanup, slot erasure and cursor
restoration. These operations all run in the supplied arena. The
backing buffers already exist at entry. The indexed dispatcher also
passes this check with three routines and 523 instructions. The
ordinary boxed version reaches an external allocator, so `--closed`
rejects it.

## Reusable boxes

In [`stackreusebench`](../learn-stack-reuse/bench/src/main.mkt), the
`branch` entry takes a free list and two caller-owned child slots.
The allocator takes a real `Box<Tree>` from the list, attaches the
children and scores the resulting tree. Every box goes back to the
list. The failure path leaves both children intact. The compiled entry
`_mk_fn12` passes `--closed` with 126 instructions, no callees and a
**16-byte** peak stack displacement. The two early returns have no
frame. The successful path reserves and releases 16 bytes. The proof
covers all control-flow paths, independent of the depth of the supplied
subtrees.

The other entry, `batch` (`_mk_fn9`), repeatedly constructs the entire
tree from a stocked pool, probes exhaustion on a live tree, scores it,
checks the result and reclaims every box. Its 284 instructions have
a **112-byte** bound. Use `--pool` on this entry for an additional
check of stack accesses specific to its layout. The reader verifies
six matched pairs of register saves and restores, the establishment
of `x21` as the address of the slot at `SP + 8`, and the direct and
indirect eight-byte accesses to that slot. No branch can skip that
initialization or jump into the middle of the restore sequence.
Unsupported stack references and changes to the alias are rejected.

The reader records the exclusive end offset above SP of each recognized
access in the ordinary instruction's argument. `flow::certify` checks
that each such offset fits the live frame. For every offset below
that extent, [`flow::byte_bound`](src/flow.proof.mkt) places the byte
strictly below the routine's entry SP and within the root budget.
`--closed` alone checks displacement. The extra layout check applies
only to `batch`. It assumes the decoder and normal pointer provenance
from the compiler. It does not establish arbitrary memory safety.

Both entries operate on existing boxes. Conventional platform allocation
and teardown take place outside them. The separate host-backed boxed
visitor below remains useful for a caller that wants to relinquish the
storage instead of returning it to a pool.

## Single-routine checks and the boxed visitor

[`frames::certify`](src/frames.mkt) consumes an array of normalized
instructions and a proposed depth before each instruction. The first
depth must be zero. Both successors of a conditional branch must have
the correct depth. A return requires depth zero. Each call uses a
strictly smaller callee budget, and its caller must have room for it.

[`trace_bound`](src/frames.proof.mkt) adds the stack reservations and
subtracts the releases along any finite control-flow trace. By induction
this independent sum equals the checked depth after the last instruction,
lies between zero and the budget, and is zero at a return. `step_bound`
composes a caller displacement with a callee's bound. A call uses its
callee's summary and has zero net effect at its continuation. Checking
the routines in callee-first order disallows an unknown or recursive
call. Backedges inside a routine are unrestricted when the depths agree.

The [listing reader](src/listing.mkt) takes the full `otool -tv` output
for the observed builds. It checks contiguous instruction addresses,
maps branch destinations to local instruction numbers, and recognizes
the observed stack adjustments and a limited set of ordinary operations.
The summary
mode supports 1,024 instructions per routine. Closed mode supports
64 routines and 2,048 instructions in total. The CLI limits input
to 192 KiB. An unsupported listing returns failure. The normalized
graph theorem assumes faithful decoding, intact control-flow targets
and call summaries. The reader has source safety proofs but no verified
ARM64 decoding theorem.

**Cleanup depends on ownership.** The generated destructor can recurse
for a nonempty box. The [source proof](../learn-stack-drain/src/forest.mkt)
establishes empty child slots at release, including for pruned branches.
`empty_drop` checks the two actual pointer loads at offsets 8 and 16,
the zero branches to instruction indices 12 and 22, and the exact
instructions on the resulting path through frame release and return.
This is a specialized check under the empty-link precondition. It
depends on the trusted S0 lowering of ownership, null representation
and tree layout.

For the boxed path `release_path` checks the runtime's own
`_mk_heap_free` wrapper for alignment eight. Each call is preceded by
the expected assignment to `w2`, and a branch cannot bypass this
assignment. The wrapper checks that the alignment is nonzero, at
most 4,096 and a power of two. The recognized path uses no stack
and tail-branches to the host `_free` stub. This specialized check
is available only in the boxed mode.

The numbers above bound generated SP movement from entry. They exclude
host allocator internals, backing storage setup, scheduler frames,
the benchmark caller, recursive reference audits and the checker's own
workspace. No claim is made about total process stack size or arbitrary
compiler versions. The runtime's allocator and source-to-machine
correspondence remain trusted.

## Reproduce on macOS ARM64

Use the four visitor guides above to build verified releases in
temporary packages. Set `POOL` to `stackreusebench`, `ARENA` to the path of `stackarenabench`,
`INDEXED` to `stackbench` and `OWNED` to `stackdrainbench`. Run the
following commands from the repository root.

```sh
set -e
out="$(mktemp -d)"
lib="$out/lib"
for sub in . cli bench; do
    mkdir -p "$lib/$sub"
    cp -R "examples/learn-stack-bound/$sub/Kamotsu.toml" "examples/learn-stack-bound/$sub/src" "$lib/$sub/"
done
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
kamotsu --package "$lib" check
kamotsu --package "$lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$lib" test --native --sanitize
printf '%s\n' '[capabilities]' 'allow = ["io", "fs", "env", "alloc"]' > "$lib/cli/Kotowari.toml"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$lib/bench/Kotowari.toml"
for sub in cli bench; do
    b="$lib/$sub"
    exe="$b/target/release/frame$sub"
    kamotsu --package "$b" build --release --native-proofs --unreviewed
    kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$exe.ofuda" "$exe"
    shasum -a 256 "$exe" "$exe.ofuda" > "$out/$sub.sha256"
    kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
    shasum -a 256 -c "$out/$sub.sha256"
done
tool="$lib/cli/target/release/framecli"
shasum -a 256 "$POOL" "$ARENA" "$INDEXED" "$OWNED"
otool -tv "$POOL" > "$out/pool.txt"
otool -tv "$ARENA" > "$out/arena.txt"
otool -tv "$INDEXED" > "$out/indexed.txt"
otool -tv "$OWNED" > "$out/owned.txt"
"$tool" "$out/pool.txt" _mk_fn12 --closed
"$tool" "$out/pool.txt" _mk_fn9 --closed
"$tool" "$out/pool.txt" _mk_fn9 --pool
"$tool" "$out/arena.txt" _mk_fn17 --closed
"$tool" "$out/indexed.txt" _mk_fn8 --closed
"$tool" "$out/indexed.txt" _mk_fn8 _mk_fn28 _mk_fn29
"$tool" "$out/owned.txt" _mk_fn29
if "$tool" "$out/owned.txt" _mk_fn29 --closed > "$out/rejected"; then
    exit 1
else
    test "$?" -eq 1
    test ! -s "$out/rejected"
fi
"$lib/bench/target/release/framebench"
```

The measured binaries had SHA-256 digests
`54e84b9e8ebad9e9f8c075a4954c1d72b8405b37b6171bf83644d5335d5ec8d7`
(pool),
`e38a0c707f74e6a9488c7ac1787b39d8250c587ad968d10cc94c3bf87b928e18`
(arena),
`c2e5459ffbbdddfaaf7c3da614ec648e37555932325620eab910f7dc61874f84`
(indexed) and
`d73072ab05fecdd328b12b2008612542f6381771d06511b21cd406f8b9e9877d`
(owned). If the binaries change, inspect the new listings and confirm
the entry points and destructor layout before using the numbers. The
CLI takes an entry symbol followed by the leaf and path symbols for
the indexed case. A single entry symbol selects the owned-tree check.

In local verification, all 1,127 library obligations replayed and
42 examples agreed with the interpreter. Independent verification
replayed 1,214 CLI and 1,197 benchmark obligations. These local builds
use the S0 trusted backend without specification approval.

Thirteen changes to the measured pooled entries failed with status 1
and empty output. The three `branch` changes referenced a missing
routine, skipped the reservation or released too many bytes. For
`batch`, eight changes left the SP displacement intact while altering
a save, restore, control-flow edge, alias or memory operand. Only
`--pool` rejected those eight. Both modes rejected the two changes
introducing a host call or an incorrect stack adjustment.

In the earlier checks, eight changed listings failed with status 1 and empty output. The
arena cases introduced a call cycle, referenced a missing function,
altered each of the two stack releases and jumped straight to an
epilogue. The boxed cases changed the alignment check, supplied
zero alignment or redirected the tail branch. Removing the caller
depth from the budget comparison also failed the source proof.

The [benchmark](bench/src/main.mkt) compares checking a single routine
with callee summaries and checking a linked pair of functions. Each
batch alternates an accepted graph with one that must fail. The
single-function cases use a budget one byte short. The linked graphs
restore only half the callee's frame in the failing case. Timing covers
the certificate check, excluding listing conversion.

| Instructions | Calls per batch | Summary, µs per check | Closed, µs per check |
| ---: | ---: | ---: | ---: |
| 64 | 131,072 | 0.137 | 0.160 |
| 1,024 | 8,192 | 2.258 | 2.197 |

The entries are medians over 16 native batches per column and size on
macOS ARM64. The linked check covers both functions, including the
callee body and the return to its caller.

The `pool` benchmark includes listing conversion. It alternates a valid
19-instruction fixture with one containing an invalid alias offset.
The median time over 16 batches of 4,096 checks was 3.662 µs per
check. The real application bounds above come from full listings.
