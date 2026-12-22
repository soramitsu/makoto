# Guarded stack bounds for the four XNU identity handlers

On the reviewed T6020 image, each successful ordinary path through one
of these handlers uses **exactly 48 additional bytes** of kernel stack.
The handler keeps 32 bytes live during a call to a shared 16-byte helper.
This result starts at the selected handler and ends at its authenticated
return. The [unrestricted analysis](../learn-stack-kernel/README.md)
still has two open diagnostic calls per handler.

| Slot | Entry | File offset | Credential field offset |
| ---: | --- | ---: | ---: |
| 24 | getuid | 9,667,512 | 0x1c |
| 25 | geteuid | 9,667,564 | 0x18 |
| 43 | getegid | 9,667,812 | 0x28 |
| 47 | getgid | 9,667,760 | 0x68 |

## How to use it

Pass a borrowed, externally authenticated image and a snapshot of the
values observed by the helper. This example uses synthetic values to
exercise a non-power-of-two slot width. It makes no assertion about
the allocator's actual slot width on a running machine.

```makoto
use guard::State;
use guard::Slot;

fn demonstration(image: &[u8]) -> bool
    ensures result ==> image.len() == 17105392
{
    let s = State {
        low: 0,
        high: 16384,
        pointer: 16096,
        factor: 44739243,
        meta: 2051,
        thread: 7,
        owner: 7,
    };
    let w = Slot { width: 96, rank: 3, excess: 32, flags: 2 };
    let placed = guard::witness(s, w);
    let one = residency::check(&image, 24, s, 4096, 4144);
    let four = residency::group(&image, s, 4096, 4144);
    let short = residency::accepts(s, 4096, 4143);
    placed && one && four && !short
}
```

`accepts` checks the snapshot, remaining capacity and closed graph alone.
`check` also binds the selected dispatch record and code. `group` checks all
four alternatives against one immutable image and one snapshot. It shares
one function-start scan, one helper check and one graph certificate.
Different snapshots require separate checks. The last two arguments are
bytes already live at entry and total usable kernel stack bytes.

## Why the two diagnostics are unreachable under the guard

The [snapshot](src/guard.spec.mkt) represents the values read on this
invocation. The helper takes the current thread from TPIDR_EL1, loads the
candidate pointer at thread offset 0x418, then checks four conditions.
Helper word indices start at zero at file offset 4,119,628.

| Branch | Requirement for fallthrough | Failure target |
| ---: | --- | --- |
| 10 | Unsigned `low <= pointer < high` | Word 34 |
| 18 | Low 32 bits of `distance * factor` strictly below `factor` | Word 34 |
| 27 | Low ten bits of the metadata halfword equal 3 | Word 34 |
| 30 | The object's first word equals the thread | Word 36 |

Here `distance = 16384 - pointer % 16384`. At a page boundary the
distance is 16,384. The proof checks the metadata table offset equals
`16 * ((pointer / 16384) % 2^32)`. The metadata and object words are
inputs, with no live kernel reads. Word 34 prepares a diagnostic
argument, words 35 and 36 call separate external bodies. The checker
rejects an invalid snapshot even if plenty of stack space is available.

The [placement theorem](src/guard.proof.mkt) gives a sufficient invariant
that does not assume the product comparison. The entire 16 KiB page must
lie in the range, the object must occupy a whole slot counted backwards
from its end, the metadata must encode class 3, and ownership must match.
For positive width and rank, let

```text
distance       = rank * width
width * factor = 2^32 + excess       0 <= excess < width
```

Since the width is a 16-bit value and the distance is at most 16,384,
the proof derives `rank * excess < rank * width <= 16384 < factor`.
Reducing the full product modulo 2^32 leaves exactly that small residual.
This works for arbitrary qualifying widths and ranks. A partial page can
pass the four guards without satisfying this stronger invariant.

## What the proofs cover

* [guard::prefix](src/guard.proof.mkt) proves the helper's reachability
  conditions for arbitrary observed values, including its diagnostic
  exits. An ordinary return at word 33 implies all four checks passed.
* [residency::profile](src/residency.proof.mkt) follows all 50 instruction
  rows, including the call, return and diagnostic edges. It accumulates
  SP changes over arbitrary finite prefixes. Analysis of either external
  diagnostic stops at its transfer, before entering its body.
* `residency::guarded` starts from a placement witness and a capacity
  bound. Every feasible prefix remains in the 47 ordinary rows. At normal
  completion the displacement is zero, with exactly 48 bytes live above
  the entry use after instruction eight. Conversely, `residency::returned`
  derives the same peak, restoration, 47-instruction length and absence
  of diagnostics for every prefix of an ordinary return trace, without
  requiring the geometric witness.
* The [executable checker](src/residency.mkt) checks the four BL offsets,
  proves the normalized rows' SP changes, and uses
  [flow::certify](../learn-stack-bound/src/flow.spec.mkt) on the 47-row
  graph only after proving the four branches fall through.
  `residency::peak` applies the matched-call theorem to each certified
  history with arbitrary existing stack use. No external stack allowance
  is supplied.

### Evidence boundary

This profile is specific to `xnu-13432.61.2~6/RELEASE_ARM64_T6020`,
UUID `B428F500-28A5-38B4-A2B2-5C50DEAA7EA9`. Check the whole-file digest
below independently. The native reader checks the file size and selected
Mach-O fields, all five adjacent function boundaries from LC_FUNCTION_STARTS,
the full selected 24-byte sysent records, all 13 words of each requested
handler and all 37 helper words including both diagnostic calls.

The mapping of words to register semantics, dispatch ABI, authenticated
call and return behavior, valid nonfaulting loads and stores, and absence
of interference with the saved frames are reviewed assumptions. A caller
must justify the observed values and the live/usable stack figures. This
does not prove XNU maintains the placement invariant, or measure those
values in a running kernel. The bound excludes exception entry, dispatch
glue, interrupts, asynchronous faults, stack switches, diagnostic bodies
and the user stack. No diagnostic callee is assigned a zero cost.

## Reproduce

Run from the Makoto checkout with the 0.2 tools on PATH. Only the last
image-specific step requires this T6020 kernel file. Everything else
uses disposable source copies.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
for part in learn-stack-bound learn-stack-identity learn-stack-identity/bench; do
    mkdir -p "$out/$part"
    cp -R "examples/$part/src" "examples/$part/Kamotsu.toml" "$out/$part/"
done
lib="$out/learn-stack-identity"
b="$lib/bench"
for dir in "$lib" "$b"; do
    kamotsu --package "$dir" fmt --check
    kamotsu --package "$dir" check
    kamotsu --package "$dir" proof-coverage --report "$dir/coverage.json"
    kamotsu --package "$dir" test --native --sanitize --coverage-report "$dir/line.info"
done
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/identitybench"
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

To repeat the negative proof checks on macOS, keep the variables above.
Each of these three independent changes left a proof obligation open.
An open goal indicates failure to certify the modified program.

```sh
for neg in owner budget frame; do
    mut="$out/$neg"
    mkdir -p "$mut"
    cp -R "$lib/src" "$lib/Kamotsu.toml" "$mut/"
    case "$neg" in
        owner)
            sed -i '' 's/if s.thread != s.owner {/if false {/' "$mut/src/guard.mkt"
            item=guard::route ;;
        budget)
            sed -i '' 's/capacity_bytes - live < 48/capacity_bytes < 48/' "$mut/src/residency.mkt"
            item=residency::accepts ;;
        frame)
            sed -i '' '/else if j == 14 {/,/else if j == 45 {/s/^        16$/        8/' "$mut/src/residency.spec.mkt"
            item=residency::movement ;;
    esac
    if kamotsu --package "$mut" prove --native-proofs --item "$item" > "$mut/rejected.log" 2>&1; then exit 1; fi
    grep -F 'error[K0201]' "$mut/rejected.log"
done
```

## Local results

The two packages passed canonical formatting and `check`. All proof
goals replayed with `makoto-linear/4`. The interpreter, native checked
builds, ASan and TSan agreed on every example and test. The suites share
dependencies, so their counts overlap.

| Package | Replayed | Tests and examples | Portable line coverage |
| --- | ---: | ---: | ---: |
| identity | 1,510 / 1,510 | 60 | 97 / 213 |
| identitybench | 1,596 / 1,596 | 61 | 11 / 157 |

The S0 release verified with 1,596 accepted evidence objects, no cache
and no proof search during verification. The rebuilt executable and Ofuda
both matched byte for byte with the locked build. Raw file SHA-256 values
from `shasum -a 256` were

```text
ae4b16ffff0248bf320620b34d5849bd61a0457c6af28e1d75c88b8b00afe031  identitybench
798cfab3ac81908b6d77f0433e0b85376fb65d0cdba538f8c6ea21768110e20e  identitybench.ofuda
```

The [native driver](bench/src/main.mkt) exercises the image-specific paths
separately. Each launch rejected 18 individual byte changes in a private
file copy and restored the original bytes. These covered header, UUID,
function starts, all four dispatch records and handlers, all four guard
branches, the helper return and both diagnostic calls. It also checked
invalid slots, every guard failure, undersized capacity and the exact fit
at the maximum machine word.

On an Apple M2 Ultra, four launches with a 512 KiB process stack limit
each ran 12 alternating-order pairs. Each timed batch checked all four
handlers 384 times, varying slot rank, metadata flags, thread, owner
and entry stack use. File loading and negative controls were untimed.
All 48 pairs had matching checksums.

| Method | Median batch time | Range |
| --- | ---: | ---: |
| Four separate checks | 273.5 ms | 68–479 ms |
| Shared validation | 34.5 ms | 17–188 ms |

Shared validation won 48 of 48 pairs. The median of the individual
paired ratios was **4.24×**. Host contention was substantial. This
measures verification throughput, independent of syscall execution time.
