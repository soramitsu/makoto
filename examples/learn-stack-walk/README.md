# Check nested allocator callbacks and slow paths

This native Makoto checker starts at an allocator entry point and
follows direct calls, tail transfers and a declared set of callback
targets. It includes their instructions and returns in the stack proof.
It can combine a `_free` root with the [boxed visitor](../learn-stack-drain/README.md).

Use [the reserve callback example](../learn-stack-reuse/callbacks/README.md)
for a closed proof over a real tree operation. It proves a 176-byte
bound from the batch entry through allocation from a reserve, both
refill handlers, exhaustion, scoring, reclamation and notifications.
The reserve exists before entry. Provisioning and final platform
release are separate operations.

For an alternative assumption about supervisor transfers, the
[transfer checker](transfers/README.md) checks the user stack across
supervisor calls and termination at breakpoints. It also follows
additional diagnostic routines and prices unresolved hooks separately.
The [two-stack example](handlers/README.md) accepts a separate handler
graph and validates the stack addresses and guard interval together.

## Two different questions

* **Default mode** requires every transfer to be accounted for. It
  rejects unresolved calls, indirect transfers without a complete
  binding, terminal diagnostics, traps and system calls. A successful
  result is conditional on the declared targets covering every
  possible runtime choice.
* **`--visible`** checks the linked frames through the boundary of
  every unexpanded site. Returning external calls must restore the
  incoming SP. Unknown tails and terminals stop the trace there.
  The printed byte count excludes stack inside those remaining sites.
  This mode never prints `closed`.

There is no unconditional finite limit for an arbitrary registered
callback. A replacement could recurse without a bound. Supply its
instructions and include every possible target to check its stack.
The installed system allocator still has open sites, including
diagnostic and logging hooks. Both complete allocator roots fail
the default check on this host.

## Binding callbacks

Each nonempty line in a [plan](plans/free.plan) names a text symbol.
The first line is the root. List the targets of its indirect transfers
after the name, separated by single spaces and in instruction order.
Use one `?` per unknown target. A missing binding, unrecognized name,
extra binding or unused routine rejects the graph. Each plan ends with
a newline. An ordinary named call is linked if its target is in the
plan. Omitted direct targets stay open.

A declaration starting with `@` defines a choice between two targets.
Choices can be nested. For instance, [the size plan](plans/good.plan)
checks dispatch through `_malloc_good_size`. A choice is implemented
as one conditional and two tail transfers with zero displacement.
The checked budget must cover both arms. The conditional and the
two tails are analysis rows and do not increase the hardware stack.

[The address query](plans/claim.plan) starts at
`_sanitizer_claimed_address`. It assumes the wrapped zone's
authenticated function pointer targets `_xzm_malloc_zone_claimed_address`.
This call retains a 16-byte frame. The target retains another 32 bytes
when calling `_mfm_claimed_address`, which uses zero. All return paths
are included. Removing the last definition leaves the nested call open
and the default check fails. This is a bound on the system allocator's
own query, independent of the sanitizer runs of the Makoto tests.

The [batch allocation](plans/batch-malloc.plan) and
[batch release](plans/batch-free.plan) fallback loops give the simplest
example of composing an independently proved bound. Each has one
indirect call with 64 live bytes. Each returning callback must restore
the incoming SP before the next iteration. If every possible callback
uses at most `K` more bytes including all its descendants, then
`64 + K` suffices for the loop regardless of the batch count. This
includes the early return when allocation fails. The plans use `?`
to keep this obligation explicit. The benchmark checks both endpoints
of the sweep, 64 and 4,144 bytes. No callback bound is inferred.

[The allocation plan](plans/malloc.plan) includes the legacy and
instrumented dispatcher, Nano alternate allocator calls, block search,
region allocation and XZone caches. [The release plan](plans/free.plan)
includes zone search and its size callbacks, sized and ordinary
release, freelist maintenance and memory advice. Both include unfair
lock contention paths, wait or wake wrappers and error handling.
The [zone check](plans/check.plan) exercises a loop that invokes a
callback and a separate tail dispatch. The bindings are hypotheses.
Check them against the active process's zone registration.

## Why the stack bound holds

1. [The reader](src/walker.mkt) assigns a PC to every normalized
   instruction, requires contiguous addresses within a routine and
   rejects local branches outside it. A queue propagates displacement
   down both branches. Inconsistent joins and unreachable rows fail.
2. Each routine starts with its own maximum live displacement. A call
   with `d` live bytes needs at least `d + callee_budget`. A normal call
   also needs a strictly smaller callee budget. A released tail can
   reuse the caller's entire allowance. The solver iterates to a fixed
   point or rejects the graph. Reentry that accumulates frames fails.
   A pure tail cycle is stack bounded and may run forever.
3. [`budget::certify`](src/budget.mkt) independently calls
   [`flow::certify`](../learn-stack-bound/src/flow.mkt) on the linked
   code and checks every open-site charge. Returning external calls
   become ordinary instructions with a mark. A terminal becomes a
   marked self-edge. The terminal cannot reach a continuation.
4. [`budget::inside`](src/budget.proof.mkt) uses the
   [matched-return induction](../learn-stack-bound/src/flow.proof.mkt)
   on arbitrary finite instruction prefixes. A return resumes the
   caller saved by the corresponding call. An extra nested stack term
   can occur only at an open site and must fit its declared allowance.
   Strict certificates rule out that term. The root returns balanced.
5. [`budget::release`](src/budget.proof.mkt) combines those traces with
   a visitor stopped at a zero-charge release call. The 32-byte
   empty-child destructor is a different call. The measured visitor
   keeps 96 bytes live at release and the checked alignment-eight wrapper
   tail-transfers to the system stub. Given an allocator bound `P`, the
   combined limit is `max(128, 96 + P)`, independent of tree height and
   the number of boxes already released.

`walker::audit` takes an additional allowance in bytes. At a non-strict
site its caller must justify that bound for **all** work below the site.
The solver charges that amount at the live depth, then checks the whole
graph. `walker::sweep` compares 256 hypothetical allowances from 0 to
4,080 bytes in steps of 16. They are sensitivity calculations. The
measurements do not establish any allowance for the host.

## Scope of the result

The native theorems concern normalized instruction rows and control
flow. The S0 lowering, ownership and empty-link contracts, disassembler,
symbol identity and order, decoder, choice construction, binding
completeness and report extraction are trusted. The first text section
defining each selected symbol wins. Duplicate definitions within that
section are rejected. Do not combine unrelated images or silently reuse
a binding file after an update. Check that deployment matches this
assumed graph, including the platform and kernel wrapper builds.

The frame-pointer reset in a syscall wrapper is accepted only after
saving SP in `x29` and a linked call with no branch bypass. This uses
the ABI's preserved `x29`. Named fatal calls are open terminals under
a nonreturn assumption. The specific names are listed in `fatal` and
`op`. Architectural traps and kernel entries remain open. No signal
frames, scheduler stack, memory access safety or termination result
is inferred from the SP bound. Limits are 96 declarations including
choices, 8,192 normalized rows, an 8 MiB listing and a 16 KiB plan.

## Measured arm64e graphs

These are static bounds over all accepted control-flow paths for the
bindings in `plans`. They apply to the exact images below. No stack
sampling is used to infer a bound.

| Plan | Bodies | Rows | Linked calls / tails | Bound indirect calls / tails | Choices | Open calls / tails / terminals | Visible bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `good` | 3 | 71 | 0 / 4 | 0 / 2 | 1 | 0 / 0 / 0 | 0 |
| `claim` | 3 | 60 | 2 / 0 | 1 / 0 | 0 | 0 / 0 / 0 | 48 |
| `check` | 3 | 50 | 1 / 3 | 1 / 1 | 1 | 0 / 0 / 1 | 48 |
| `batch-malloc` | 1 | 31 | 0 / 0 | 0 / 0 | 0 | 1 / 0 / 0 | 64 |
| `batch-free` | 1 | 28 | 0 / 0 | 0 / 0 | 0 | 1 / 0 / 0 | 64 |
| `malloc` | 59 | 5,889 | 105 / 38 | 4 / 5 | 3 | 71 / 3 / 48 | 800 |
| `free` | 73 | 6,219 | 97 / 75 | 4 / 8 | 5 | 74 / 2 / 95 | 944 |

The `good` graph closed under the declared Nano and XZone choices.
The zero bound means its routines do not decrement SP. The `claim`
graph closed with a 48-byte bound under its XZone binding. The other
five graphs were refused in strict mode. On the checked consuming
visitor the visible limit is **1,040 bytes** from entry, including
the system `free` path. The `malloc` figure starts at the system entry
and excludes the box constructor. These figures extend the earlier
[dispatch-only analysis](../learn-system-stack/README.md) by following
more calls. They still exclude the cost of unexpanded operations.

The [native benchmark](bench/src/main.mkt) compares scanning all rows
on each relaxation pass with retaining just the list of call and tail
edges. Both methods include parsing once per sweep and independent
certification of every result. Both reuse the decoded graph for the
256 hypothetical allowances. File loading, the reference sweep and
comparison of all 256 entries are outside each clock pair.

| Graph | Dense median ms | Sparse median ms | Median paired ratio | Sparse wins |
| --- | ---: | ---: | ---: | ---: |
| `good` | 3 | 3 | 1.00× | 13/48 |
| `claim` | 3 | 3 | 1.00× | 12/48 |
| `check` | 3 | 3 | 1.00× | 21/48 |
| `batch-malloc` | 3 | 3 | 1.00× | 8/48 |
| `batch-free` | 4 | 3 | 1.00× | 19/48 |
| `malloc` | 133 | 55 | 1.34× | 30/48 |
| `free` | 121 | 111 | 1.19× | 24/48 |

Three launches of 16 alternating pairs per graph agreed on all 336
comparisons. The five small plans had median paired ratios of 1.00.
Timing noise was substantial. For example, sparse free
sweeps took 13–475 ms. Recheck the selection on an idle machine.
At the largest hypothetical allowance, the `malloc` and `free` budgets
were 4,864 and 5,008 bytes respectively. The peak visible frame and the
deepest open site can occur on different paths.

## Reproduce on macOS arm64

Use the prebuilt Makoto 0.2 tools. Set `OWNED` to the checked
`stackdrainbench` release from the [visitor guide](../learn-stack-drain/README.md).
Check the images before using the supplied binding assumptions.

| Input | Measured identity |
| --- | --- |
| Visitor SHA-256 | `d73072ab05fecdd328b12b2008612542f6381771d06511b21cd406f8b9e9877d` |
| System allocator UUID | `37623B3E-A3F4-33C0-94CD-523965B9906A` |
| Platform UUID | `145F116B-0C43-33EC-84B4-78D556D88B14` |
| Kernel wrapper UUID | `F70DBC7E-C99B-3321-BE30-BEC88573C2C2` |
| Concatenated listing SHA-256 | `ce849488b84b95c432938e854f2dfa89256d36968cb4cf975adddc8e66d83c9f` |

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
for part in learn-stack-bound learn-stack-walk learn-stack-walk/cli learn-stack-walk/bench; do
    mkdir -p "$out/$part"
    cp -R "examples/$part/src" "examples/$part/Kamotsu.toml" "$out/$part/"
done
lib="$out/learn-stack-walk"
cp -R examples/learn-stack-walk/plans "$lib/"
kamotsu --package "$lib" check
kamotsu --package "$lib" proof-coverage --report "$out/walker.json"
kamotsu --package "$lib" test --native --sanitize --coverage-report "$out/walker.info"
printf '%s\n' '[capabilities]' 'allow = ["env","fs","io","alloc"]' > "$lib/cli/Kotowari.toml"
printf '%s\n' '[capabilities]' 'allow = ["env","fs","io","alloc","time"]' > "$lib/bench/Kotowari.toml"
for sub in cli bench; do
    b="$lib/$sub"
    exe="$b/target/release/walk$sub"
    kamotsu --package "$b" build --release --native-proofs --unreviewed
    kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$exe.ofuda" "$exe"
    shasum -a 256 "$exe" "$exe.ofuda" > "$out/$sub.sha256"
    kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
    shasum -a 256 -c "$out/$sub.sha256"
done
all="$out/all.txt"
dyld_info -uuid -disassemble /usr/lib/system/libsystem_malloc.dylib > "$all"
for image in platform kernel; do
    dyld_info -arch arm64e -uuid -disassemble "/usr/lib/system/libsystem_$image.dylib" >> "$all"
done
shasum -a 256 "$OWNED" "$all"
otool -tv "$OWNED" > "$out/owned.txt"
tool="$lib/cli/target/release/walkcli"
"$tool" "$all" "$lib/plans/good.plan"
"$tool" "$all" "$lib/plans/claim.plan"
head -n 2 "$lib/plans/claim.plan" > "$out/unlinked.plan"
if "$tool" "$all" "$out/unlinked.plan" > "$out/strict"; then
    exit 1
else
    test "$?" -eq 1
    test ! -s "$out/strict"
fi
for part in check batch-malloc batch-free malloc free; do
    plan="$lib/plans/$part.plan"
    if "$tool" "$all" "$plan" > "$out/strict"; then
        exit 1
    else
        test "$?" -eq 1
        test ! -s "$out/strict"
    fi
    "$tool" "$all" "$plan" --visible
done
"$tool" "$all" "$lib/plans/free.plan" --visible "$out/owned.txt" _mk_fn29
for trial in 1 2 3; do
    for part in free malloc claim good check batch-malloc batch-free; do
        "$lib/bench/target/release/walkbench" "$all" "$lib/plans/$part.plan"
    done
done
```

With the transfer module included, the library passed 2,424 obligations.
All 123 cases agreed in the interpreter, checked native, ASan and TSan
builds. Tests exercised 464 of 506 executable lines. CLI and benchmark
verification replayed 2,487 and 2,478 goals respectively. The measured builds use the
local unreviewed S0 policy. The locked rebuilds reproduced both
executables and their Ofuda byte for byte.

Four scratch mutations failed proof replay when they ignored strict
mode, dropped the open charge, omitted the caller or let a callee
exceed its allowance. The native reader also rejected a missing
binding, two reentrant callback plans, an incomplete listing and
the heap wrapper presented as the visitor.
