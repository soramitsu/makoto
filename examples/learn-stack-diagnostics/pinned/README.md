# Checking diagnostic frames against the pinned XNU file

This package checks stack accounting against the same offline T6020
image as the [original checker](../README.md). It checks 610 positions
in the entry bodies and shared routines and 146 more in the admission
helper. The first 610 correspond to 571 graph rows because three more
13-instruction entries share the first entry's projection.

**Scope.** The result is a conditional, local frame and reentry bound
for the pinned build. Validation reads a file into private memory.
It never invokes the diagnostic routines. The checker cannot determine
an available stack size or a verified budget for every transitively
called function. A successful response must not be interpreted as an
unconditional deployed-kernel guarantee.

## Example

[`envelope::verify`](src/envelope.mkt) accepts the complete file and
two scratch slices of 571 elements. It checks all four identity slots
together. [`envelope::batch`](src/envelope.spec.mkt) does this once
per immutable borrow and computes each answer separately.

```makoto
use envelope::Layout;
use spine::Row;
use nest::Mark;

fn example_run(data: &[u8]) -> bool {
    let mut rows = [Row { kind: 6, arg: 0, depth: 0, base: 0 }; 571];
    let mut marks = [Mark { phase: 0, event: 0 }; 571];
    let q = [
        Layout { seed: 0, limit: 4, external: 64, live: 32, capacity: 2448 },
        Layout { seed: 0, limit: 4, external: 64, live: 32, capacity: 2447 },
    ];
    let mut answers = [0u8; 2];
    let checked = envelope::batch(&data, &mut rows, &mut marks, &q, &mut answers);
    checked && answers[0] == 1 && answers[1] == 0
}
```

Discard all output on a false return. A true return means each answer
is valid for the supplied assumptions. A one means the proposed
reserve fits. A zero means insufficient capacity or no positive
external allowance. The formula uses mathematical integer addition
and checked runtime arithmetic.

```text
capacity >= live + 736 + 496 * nest::bound(seed, limit) + 128 + external
```

The example has three possible retained reentries, 32 live bytes and
an illustrative external allowance of 64 bytes. That gives 2,448
bytes. These numbers are test inputs. For an unknown initial counter,
the existing [reentry theorem](../reentry/README.md) permits using
`u32::MAX` for a conservative upper bound.

## What connects the proof to the bytes

1. The parent `wire::graph` checks dispatch records, body stamps,
   function boundaries, transfers and graph constraints. `nest::identity`
   checks the counter phases. [`envelope::frame`](src/envelope.proof.mkt)
   adds per-position agreement of displacement with the row, including
   pre-index saves and post-index loads, and checks the direct stack
   access extent against the larger of the two adjacent frame depths.
   Its bound includes suspended callers at the matching return link.
2. `envelope::linked` proves the direct call at the marked dispatch
   position lands at the start of the checked body. The
   [body reader](src/body.mkt) checks the adjacent function-start
   boundary and a rolling stamp. Each little-endian instruction is
   checked against the [projection](src/body.spec.mkt), including
   stack changes, call positions, fallthrough, forward branch targets
   and the return. A rolling stamp is a regression check. Verify the
   whole input digest separately as below.
3. [`body::lift`](src/body.proof.mkt) proves that any prefix following
   this projection follows [`gate::edge`](../helpers/src/gate.spec.mkt).
   `equal_cost` derives the cumulative charge from a stack displacement
   history starting at zero and following the instruction updates.
   `stack` bounds every such prefix by 128 bytes, checks the direct
   access extent, and proves restoration and a passing counter test on
   the ordinary return. `envelope::admission` adds the active helper to
   the actual caller prefix, including a supplied nested cost only at
   a call site. These are induction proofs over all matching histories.
4. The caller still needs the [counter contract](../reentry/README.md).
   It assumes the recorded memory events, stable fresh readings and
   limit, preservation on completed calls and no unaccounted reentry.
   [`ledger::records`](../helpers/src/ledger.proof.mkt) can justify
   completed admission events from their individual path records.

The projection is specific to already reviewed words. It relies on
the parent transfer decoder, the mapping of the fresh readings and
comparisons, and the interpretation of remaining straight-line words
and addressing modes. It checks direct SP-relative extents in the
covered forms. It does not prove absence of indirect aliases, changes
to saved frames, faults, interrupts or stack switching. The 15 remaining
external dispatcher sites and the helper's 23 nested call sites
require independent evidence about their active subtrees and returns.
`external` must cover every nested call subtree. The combined 128-byte
and external allowance must also cover each other direct subtree.
The unrestricted graph still admits the earlier positive-cost cycle.

The [next example](../calls/README.md) derives local frame bounds
for all 38 sites from this file. Its [chain proof](../calls/README.md#following-calls-beyond-the-first-body)
checks four layers and accounts for stack still live at every
outstanding transfer.

## Tests and native timings

The [driver](bench/src/main.mkt) validated the pinned file on six
launches. Each launch changed 25 separate positions in the private
buffer, checked that each change was rejected, restored it and
rechecked the original. The shared routines, four entries, function
directory, marked call and admission body all have negative controls.
A separate disposable source tree with eight weakened checks left
nine proof goals open.

| Package | Replayed goals | Tests and examples | Portable lines |
| --- | ---: | ---: | ---: |
| Library | 4,420 / 4,420 | 160 | 257 / 296 |
| Driver including library | 4,521 / 4,521 | 163 | 22 / 144 |

Checked native, ASan and TSan results agreed with the interpreter.
The release exercises the input and timing paths outside portable
line coverage. Independent verification against the published sources
accepted all 4,521 regenerated goals with no search or cache. A locked
rebuild reproduced the executable and Ofuda byte for byte. This is an
unreviewed local S0 build using the trusted native backend.

Timing excludes file IO and the mutation tests. Each timed call
checks 256 layouts, varying initial counter, limit, live stack and
external allowance. It includes the first validation of every group.
The generator checks 128 exact fits and 128 one-byte deficits in
each batch, including the two counter wrap cases. Both schedules
use the same `batch` function. All 96 alternating pairs agreed.

| Layouts per validation | Full validations | Fresh median ms | Grouped median ms | Grouped wins |
| ---: | ---: | ---: | ---: | ---: |
| 8 | 32 | 206 | 4 | 48 / 48 |
| 32 | 8 | 226 | 1 | 48 / 48 |

Wall times varied considerably under contention on the shared arm64
host. One grouped measurement fell below the millisecond timer
resolution. The useful comparison is the reduction from 256 full
validations to 32 or 8. The timing measures the offline Makoto checks.
It does not measure XNU's execution time.

## Reproduce

Use the pinned Makoto 0.2 tools from the repository root. The library,
proof replay and portable examples need no kernel file. The release
measurement requires the same file as the parent checker, build
`xnu-13432.61.2~6/RELEASE_ARM64_T6020`. Stop on a digest mismatch.
The shell commands only stage the source packages and invoke the
toolchain, integrity checks and native executable.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
root=learn-stack-diagnostics
for part in learn-stack-bound "$root" "$root/reentry" "$root/helpers" "$root/pinned" "$root/pinned/bench"
do
    mkdir -p "$out/$part"
    cp -R "examples/$part/src" "examples/$part/Kamotsu.toml" "$out/$part/"
done
p="$out/$root/pinned"
b="$p/bench"
for pkg in "$p" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/goals.json"
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info"
done
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/pinbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$b" build --release --native-proofs --unreviewed --locked
shasum -a 256 -c "$out/first.sha256"
printf '%s\n' '[capabilities]' 'allow = ["io","alloc","env","fs","time"]' > "$out/read.toml"
kamotsu --package "examples/$root/pinned/bench" verify --policy "$out/read.toml" --unreviewed "$bin.ofuda" "$bin"
kernel=/System/Library/Kernels/kernel.release.t6020
echo "94d455e337f6f47d76a198e6961b097403f7a795cb8ab4ce2107ca8e2c7e49dc  $kernel" | shasum -a 256 -c
for trial in 1 2 3 4 5 6
do
    (ulimit -s 512 && "$bin" "$kernel") > "$out/run$trial"
done
```

Each output line contains the pair index, number of layouts per
validation, elapsed milliseconds and count of accepted layouts.
The executable returns a nonzero status on an input, validation,
mutation or answer mismatch.
