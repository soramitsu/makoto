# Stack use across allocator hooks, diagnostics and kernel transfers

[transferbench](src/main.mkt) checks the user stack of the arm64e
routines declared in [a plan](plans). It uses the same symbol and
callback format as [walkcli](../README.md#binding-callbacks). It adds
a supervisor transition model and keeps unknown indirect hooks
separate from other external user code. For an allocator whose entire
hook implementation is available in Makoto, see the [boxed tree with
a bounded event buffer](../../learn-stack-reuse/hooks/README.md).

### Reading a result

* Without options the program prints `user` only when every reachable
  user transfer resolves under the supplied bindings and the transfer
  rules below. Unknown hooks, named fatal calls with missing bodies,
  ordinary unresolved calls and external tail transfers reject the plan.
* `--open` prints `conditional`. The visible number accounts for all
  linked frames. The next four counts distinguish external user sites,
  unresolved hooks, supervisor calls and terminal traps. The two
  columns after the bound indirect calls and tails show what charging
  4,080 bytes at just one category of unresolved site would cost.
  These are conditional calculations. No hook bound is inferred.
* `--bench` compares a full solution at every allowance pair with a
  three-certificate calculation on the same graph. Every result is
  checked against the full solver.

A zero exit code for `user` is still conditional on the loaded images,
the completeness of the declared runtime targets and the separation
of stacks. The original [walkcli](../README.md) retains its stricter
default and rejects even supervisor calls and traps.

### What the proofs establish

[The implementation](../src/ports.mkt) and its
[contracts](../src/ports.spec.mkt) check the following normalized
instruction classes in addition to the original call and return graph.

| Mark | Interpretation | Continuation |
| ---: | --- | --- |
| 0 | Linked instruction | Checked by `flow::certify` |
| 1, 2, 3 | External user call, tail, nonreturning diagnostic | Return balanced, tail with zero live frame, or stop |
| 4 | `svc #0x80` | If the call returns, resume at the next user PC with the saved link and SP |
| 5 | `brk` with a valid immediate | Stop the user trace at the trap |
| 6, 7 | Unresolved indirect hook call or tail | Return balanced or tail with zero live frame |

The [proofs](../src/ports.proof.mkt) apply to arbitrary finite prefixes
of matched instruction traces, including loops and called functions.

1. `endpoint` bounds the active user frames. A hook allowance must
   cover the hook's entire subtree, including any reentry. A resolved
   callback instead uses its own checked instructions.
2. `transfer` shows that executing the transfer instruction preserves
   user displacement. The normalized supervisor call has the next PC
   as its sole successor. A trap is represented by a self-edge so the
   proof gives it no user continuation.
3. `separated` bounds the two displacements independently, using a
   second checked graph and matched trace for an active handler. A
   handler root return restores its own entry SP. The executable
   `ports::pair` checks a nominated transfer PC and both graphs against
   separate capacities. Its examples include a 16-byte caller with a
   48-byte handler, a 47-byte handler allowance and an invalid recursive
   handler. To cover multiple handlers every possible target needs
   evidence. The [paired model](../handlers/README.md) adds two
   descending regions and checks the guard gap at every pair of depths.
4. `release` composes a visitor prefix at the heap wrapper with the
   system release graph. A 32-byte empty-child destructor is a separate
   call. The measured visitor has 96 bytes live at release. The bound
   is `max(128, 96 + allocator_peak)` for the measured visitor.

The measured system inputs contain the user library wrappers. **No
XNU handler graph was supplied.** The actual kernel stack has no
numerical certificate here. The user result assumes supervisor work
uses a separate stack, returns to the saved user context on normal
completion and cannot asynchronously push frames on the user stack.
A signal handler, debugger resumption after a breakpoint or user
upcall needs its own model. The loader, symbols, disassembler, decoder,
normalization, ABI, no-return classification, S0 and call-target
coverage remain trusted. As in the original analysis the quantity
measured is SP displacement. It does not imply termination or validate
every memory access.

### Measured macOS arm64e graphs

All numbers below use the [recorded binaries](../README.md#reproduce-on-macos-arm64).
Counts are sites in the linked graph, including each selected
alternative. The log and check plans assume the listed Nano and XZone
targets. A plan beginning at an internal routine is scoped to that entry.

| Plan | Bodies | Rows | External user sites | Unknown hooks | Supervisor calls | Traps | User bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [advice](plans/advice.plan) | 4 | 38 | 0 | 0 | 1 | 0 | 32 |
| [log](plans/log.plan) | 3 | 49 | 0 | 0 | 0 | 1 | 48 |
| [check](plans/check.plan) | 3 | 50 | 0 | 0 | 0 | 1 | 48 |
| [lock](plans/lock.plan) | 6 | 154 | 0 | 0 | 1 | 5 | 96 |
| [unlock](plans/unlock.plan) | 5 | 80 | 0 | 0 | 1 | 3 | 48 |

Both lock graphs include the slow routine and error path inside the
kernel wrapper. The lock graph includes the recursive and corrupt-lock
diagnostics. Unlock includes the unowned-lock diagnostic. These
diagnostics write crash annotations and trap. Removing the unowned-lock
routine leaves one external site and the default check refuses the plan.

The next six graphs still require `--open`.

| Plan | Bodies | Rows | External user sites | Unknown hooks | Supervisor calls | Traps | Visible B | External 4,080 B | Hooks 4,080 B |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [install](plans/install.plan) | 1 | 5 | 0 | 1 | 0 | 0 | 0 | 0 | 4,080 |
| [flush](plans/flush.plan) | 6 | 80 | 0 | 1 | 1 | 0 | 96 | 96 | 4,176 |
| [fatal](plans/fatal.plan) | 15 | 474 | 35 | 1 | 2 | 3 | 1,872 | 5,856 | 5,952 |
| [register](plans/register.plan) | 25 | 840 | 35 | 13 | 4 | 11 | 1,904 | 5,888 | 5,984 |
| [free](plans/free.plan) | 87 | 6,697 | 123 | 3 | 6 | 78 | 1,920 | 5,904 | 6,000 |
| [malloc](plans/malloc.plan) | 73 | 6,367 | 111 | 2 | 7 | 40 | 2,256 | 6,240 | 6,336 |

The release graph now includes `_malloc_vreport`, `__malloc_put`,
the flush and write path, and the diagnostic signal wrapper. The
boxed visitor therefore reaches **2,016 visible bytes**. The previous
1,040-byte figure stopped earlier at unresolved transfers. Formatter,
backtrace, cancellation and logging sites still have open work.
An unrestricted callback can consume unbounded space.

### Faster allowance queries

Fix a graph with base bound `B`, one result `E` charging only external
sites at limit `L` and one result `H` charging only hooks at `L`.
For arbitrary whole-byte allowances `e` and `h` from 0 through `L`,
`ports::peak` returns

```text
max(B, E − (L − e), H − (L − h))
```

`envelope` proves the bound for the full rectangle. At a trace position
with no unexpanded user work the base certificate suffices. At either
kind of open site its certificate bounds the active stack plus `L`,
so we can subtract the unused part of that allowance. The formula
uses checked subtraction and rejects out-of-range requests with
`usize::MAX`. A caller must keep certificates tied to their graph.
For example, `ports::peak(1920,5904,6000,4080,512,256)` gives 2,336
bytes from the release entry, conditional on those two allowances.

[The native benchmark](src/main.mkt) includes decoding once for each
method, propagation and checking the certificates. The baseline solves
all 256 pairs from 0 to 4,080 bytes on each axis in steps of 272.
The optimized version solves three endpoints then evaluates the 256
queries. The benchmark reads files and prepares its reference before
timing, alternates the timed order and checks every entry outside the
timer. All **528 pairs** agreed across three runs of 16 pairs per
plan. The ratios are medians of paired durations.

| Plan | 256 solves, median ms | Three endpoints, median ms | Paired ratio | Faster / tied / slower |
| --- | ---: | ---: | ---: | ---: |
| advice | 3 | 3 | 1.10× | 24 / 16 / 8 |
| log | 4 | 3 | 1.20× | 25 / 11 / 12 |
| lock | 3 | 3 | 1.00× | 21 / 16 / 11 |
| unlock | 3 | 3 | 1.00× | 22 / 15 / 11 |
| check | 3 | 3 | 1.00× | 20 / 11 / 17 |
| install | 3 | 3 | 1.00× | 16 / 14 / 18 |
| flush | 3 | 3 | 1.00× | 20 / 13 / 15 |
| fatal | 4 | 3 | 1.33× | 28 / 15 / 5 |
| register | 5 | 3 | 1.63× | 40 / 3 / 5 |
| free | 79.5 | 5 | 12.18× | 46 / 1 / 1 |
| malloc | 52 | 5 | 6.31× | 47 / 0 / 1 |

These were shared-host measurements. Small graphs are often dominated
by loading symbols from the in-memory listing. Timer resolution and
scheduling noise make the small differences inconclusive. The benefit
was most consistent on `free` and `malloc`. These times measure stack
analysis and say nothing about the speed of macOS allocation.

### Reproduce on macOS arm64

Use the prebuilt Makoto 0.2 tools from the checkout root. Set `OWNED`
to the `stackdrainbench` executable from the [boxed visitor](../../learn-stack-drain/README.md).
Check the SHA-256 values and UUIDs against the [image table](../README.md#reproduce-on-macos-arm64).
An image change requires rechecking symbol names and bindings.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
for part in stack-bound stack-walk stack-walk/transfers; do
    pkg="$out/learn-$part"
    mkdir -p "$pkg"
    cp -R "examples/learn-$part/Kamotsu.toml" "examples/learn-$part/src" "$pkg/"
done
lib="$out/learn-stack-walk"
b="$lib/transfers"
cp -R examples/learn-stack-walk/transfers/plans "$b/"
kamotsu --package "$lib" check
kamotsu --package "$lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$lib" test --native --sanitize --coverage-report "$out/cross.info"
printf '%s\n' '[capabilities]' 'allow = ["env","fs","io","alloc","time"]' > "$out/policy.toml"
bin="$b/target/release/transferbench"
kamotsu --package "$b" build --release --native-proofs --unreviewed
shasum -a 256 "$bin" "$bin.ofuda" > "$out/transfers.sha256"
kamotsu --package "$b" verify --policy "$out/policy.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
shasum -a 256 -c "$out/transfers.sha256"

all="$out/all.txt"
dyld_info -uuid -disassemble /usr/lib/system/libsystem_malloc.dylib > "$all"
for image in platform kernel; do
    dyld_info -arch arm64e -uuid -disassemble "/usr/lib/system/libsystem_$image.dylib" >> "$all"
done
otool -tv "$OWNED" > "$out/owned.txt"
shasum -a 256 "$OWNED" "$all"
for name in advice log lock unlock check; do
    "$bin" "$all" "$b/plans/$name.plan"
done
for name in install flush fatal register free malloc; do
    plan="$b/plans/$name.plan"
    if "$bin" "$all" "$plan" > "$out/refused"; then
        exit 1
    else
        test "$?" -eq 1
        test ! -s "$out/refused"
    fi
    "$bin" "$all" "$plan" --open
done
"$bin" "$all" "$b/plans/free.plan" --open "$out/owned.txt" _mk_fn29
for trial in 1 2 3; do
    for name in advice log lock unlock check install flush fatal register free malloc; do
        "$bin" "$all" "$b/plans/$name.plan" --bench > "$out/$name.$trial"
    done
done
```

The local S0 run replayed all 2,424 library obligations and the
independent verifier accepted all 2,526 release obligations without
search. The locked rebuild reproduced the executable and Ofuda byte
for byte. The raw SHA-256 of the executable was
`427b8207ff4b72b766ca33c8b113365181ace3f71d9c2636e8afcc28f8a68a7d`.
All 123 tests and examples agreed across interpreter, native, ASan
and TSan. Line coverage was 464/506, including 27/27 in `ports.mkt`.

Five scratch mutations failed proof replay. They admitted an unknown
hook in closed mode, forgot the live depth at an external site,
omitted one hook charge, resumed two instructions after a supervisor
call or selected the wrong endpoint. Six native controls rejected
a missing binding, positive-depth reentry, a missing error helper,
an omitted abort routine, incomplete system images and a release
wrapper presented as the visitor.
