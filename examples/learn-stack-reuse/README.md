# Reuse owned boxes for iterative tree scoring

For missing handlers, reentry and diagnostic overflow, see the
[bounded hook example](hooks/README.md).

A fixed supply of real Makoto `Box<Tree>` values can serve many
predictions. `pool::join` allocates a parent from the free list.
`pool::consume` computes the clipped supply and demand totals and
returns every box to that list. Both operations use owned links and
local variables. They need no backing arrays or runtime allocator
calls once the caller has provisioned the boxes.

The [heap benchmark](heap/README.md) includes initial provisioning and final shutdown in both schedules.

[The callback benchmark](callbacks/README.md) measures and proves both reserve refill policies, exhaustion and final return to the reserve.

## One slot, two uses

A free slot contains two zero bytes, an empty right link, and the next
free box in its left link. The following checked function starts with
one slot, allocates a leaf and returns the slot for another call.

```makoto
use pool::Tree;

fn once(p: &mut Option<Box<Tree>>) -> [u8; 2]
    requires pool::free(p, 1)
    ensures pool::free(p, 1)
    ensures result[0] == 13 && result[1] == 17
{
    let mut left: Option<Box<Tree>> = None;
    let mut right: Option<Box<Tree>> = None;
    let ok = pool::join(&mut p, &mut left, &mut right, 13, 17, 1, 0);
    assert ok;
    let root = match left {
        Some(n) => n,
        None => { return [0u8, 0u8]; },
    };
    pool::consume(root, &mut p, true, 1, 0)
}
```

The [round-trip example](src/pool.mkt) runs this pattern twice with
different features and traversal modes. After each allocation it also
tries to allocate from the empty pool while the tree is live.

The final two arguments of each operation are erased mathematical
integers. A caller establishes them during construction.

| Operation | First witness | Second witness |
| --- | --- | --- |
| `join(p, x, y, a, b, k, d)` | Exactly `k` boxes free | A height bound `d` covering both children |
| `consume(tree, p, fast, bound, slots)` | A height bound covering the entire tree | Exactly `slots` boxes already free |

Empty children have height zero. A leaf has height one. On successful
allocation the parent replaces `x`, with the original `x` and `y` as its
left and right children. The new `y` is empty. The parent has a height
bound of `d + 1`. If no slot is available, `join` returns false with
both children and the pool unchanged. An upper bound on height may
be loose. It never truncates the prediction.

## Traversal and reclamation

The [implementation](src/pool.mkt) threads a stack of pending visits
through the boxes it already owns. A saved parent holds its predecessor
on the left and a deferred subtree on the right. After that subtree has
been taken, the next resume detaches the predecessor, clears both payload
bytes and returns the box to the pool.

The complete traversal saves every parent. The optimized traversal
moves a sole right child to the left and recycles nodes with at most
one child immediately. Once **both** bytes reach 255 it skips further
score updates. It still traverses the outstanding links to reclaim all
nodes. Both schedules take linear work and constant extra runtime
storage. A caller must keep the pool alive or dismantle it iteratively.
Dropping a long linked free list as a single object may recurse.

The [contracts](src/pool.spec.mkt) and [induction lemmas](src/pool.proof.mkt)
establish three properties for arbitrary finite tree shapes with
valid witnesses.

- Both output bytes equal a recursive reference that visits both
  children and clips after each addition. Raising a sufficient height
  bound preserves the reference value. This permits the optimized
  unary path to reuse its parent's bound.
- The number of free boxes plus the number still in the current
  subtree, pending frames and deferred children is constant. The
  final pool contains exactly `slots + cost(tree, bound)` cleared boxes.
  The contract specifies the shape and count of reusable slots. It
  leaves the order of allocation addresses unspecified.
- The loop measure is `4 * outstanding - 2 * frames + empty`. Here
  `empty` is one for an empty current subtree and zero otherwise.
  Saving a parent adds a frame. Taking a deferred child clears the
  empty bit. Recycling a box reduces the outstanding count by one and
  removes at most one frame. Each step strictly decreases this
  nonnegative measure. It is erased before execution.

## Boundary of the stack check

The [benchmark](bench/src/main.mkt) provisions its free list outside
the measured calls. On shutdown it detaches each link before dropping
the individual box. This also handles partial provisioning failures.
The bounded allocator here operates entirely within a caller-supplied
pool. Provisioning and final return to the system heap remain outside
the measured entry. See [the native frame check](../learn-stack-bound/README.md)
for the compiled ARM64 check and assumptions about Makoto stage S0.

The measured `branch` entry takes two supplied subtrees and a free
list. It allocates a parent, scores both channels and reclaims the
result. Its bound is **16 bytes** from entry over 126 instructions,
including allocation failure. The `batch` entry repeats a larger
transaction and uses **112 bytes** across 284 instructions. Neither
entry calls another routine in this build. The layout check of the
saved registers and local stack slot applies to `batch`. The
`branch` check covers stack-pointer displacement.

## Reproduce from the repository root

Put the Makoto 0.2 tools on the path. The temporary copy keeps local
policy, evidence and release locks outside the example.

```sh
set -e
out="$(mktemp -d)"
pkg=examples/learn-stack-reuse
lib="$out/lib"
b="$lib/bench"
mkdir -p "$b"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$lib/"
cp -R "$pkg/bench/Kamotsu.toml" "$pkg/bench/src" "$b/"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
kamotsu --package "$lib" fmt --check
kamotsu --package "$lib" check
kamotsu --package "$lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$lib" test --native --sanitize

printf '%s\n' '[capabilities]' 'allow = ["io", "time", "alloc"]' > "$b/Kotowari.toml"
bin="$b/target/release/stackreusebench"
kamotsu --package "$b" build --release --native-proofs --unreviewed
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
shasum -a 256 -c "$out/first.sha256"
for run in 1 2 3; do
    (ulimit -s 512 && "$bin") > "$out/timings.$run"
done
wc -l "$out"/timings.*
```

The library replayed **386 of 386** obligations under `makoto-linear/4`.
All 12 examples passed in the interpreter and agreed across normal
native, AddressSanitizer and ThreadSanitizer builds. The examples include
a nonempty pool, failed allocation with two live children, a fork,
a sole right child, a loose height witness, single-channel saturation,
immediate saturation of both channels and reuse after exhaustion.

For negative controls, four separate changes in scratch copies failed
`kamotsu check` with `K0201`. Discarding the right child broke the
parent layout contract. Leaving demand nonzero broke the free-list
invariant. Omitting recycling on a unary path broke slot conservation.
Stopping score updates after only one channel saturated broke the
two-channel addition contract.

## Native measurements

The [benchmark](bench/src/main.mkt) provisions the pool once per
workload. For kinds 0–4 each timed cycle builds a tree using every box, tries to add
one more parent to the live tree, checks that the allocation fails,
then scores and reclaims the tree. The loop invariant proves the full
pool is available at the start of the next cycle. Two empty root slots
belong to the caller. No system allocation or timer read occurs inside
`batch`. Each call checks the output bytes against the workload and
contributes to a rolling checksum.

Kind 5 prepares two opposite paths of 1,048,576 boxes each. Before
timing, `prepare` checks that attempting a join with an empty pool
leaves both trees intact. The measured call uses one free slot to
join the children, visits the resulting fork and restores the full
pool. The deepest leaf of each path contributes to a different byte.
Both bytes must match the expected values on each trial. The proof
of `branch` accepts arbitrary finite shapes with a sufficient height
witness.

The following macOS ARM64 results cover 16 alternating pairs per run
and three runs with a 512 KiB process stack. The median ratio uses the
48 individual `full_ms / fast_ms` values. The two time columns are
separate medians, so their quotient can differ from the paired ratio.

| Kind | Path | Boxes | Cycles per batch | Full ms | Fast ms | Paired ratio | Fast wins |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | Left | 131,072 | 32 | 25 | 12.5 | 1.88× | 47/48 |
| 1 | Right | 131,072 | 32 | 42 | 25.5 | 1.60× | 35/48 |
| 2 | Alternating | 131,072 | 32 | 31 | 19 | 1.58× | 41/48 |
| 3 | Only supply saturates | 131,072 | 32 | 39 | 22 | 1.70× | 41/48 |
| 4 | Both saturate at root | 131,072 | 32 | 37.5 | 21 | 1.98× | 42/48 |
| 2 | Short alternating | 31 | 131,072 | 36 | 19.5 | 2.04× | 42/48 |
| 5 | Two deep subtrees | 2,097,153 | 1 | 10.5 | 4 | 3.00× | 46/48 |

All 336 pairs matched. The runs shared the host with other jobs.
The shortest fork visits took 3 ms on a millisecond clock, so treat
their speedup as approximate. The local unreviewed S0 release replayed
545 of 545 obligations in independent verification. The locked rebuild
matched both the executable and its Ofuda byte for byte.
