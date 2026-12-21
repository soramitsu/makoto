# Stack-safe traversal of owned boxed trees

For a checked proof that cleanup finishes without a machine counter,
use [the height-certified visitors](../learn-stack-drain/README.md).
They accept a proof-only height argument in addition to the scoring
depth. The two-argument API here remains available.


The [three visitors](src/forest.mkt) take ownership of a `Box<Tree>`
and return `[supply, demand]` with each total capped at 255. They do
not allocate a second stack or copy the tree. For reusable inputs see
[the indexed model](../learn-stack-visitors/README.md).

| Entry point | Work performed |
| --- | --- |
| `forest::full` | Accumulate every node in the requested depth |
| `forest::fast` | Visit left first and stop accumulating when both channels saturate |
| `forest::right_first` | Exchange child links before descending, so a saturated right subtree can skip the left |

The depth counts levels including the root. At zero the output is
`[0, 0]`. At one only the root contributes. `u64::MAX` covers every
physically representable tree. A child contributing `[255, 1]`
does not close the demand channel by itself.

## How traversal and cleanup work

At descent, the current node becomes a saved frame. Its left link
holds the previous frame and its right link holds the unvisited sibling.
When the visitor finishes a subtree, it takes that sibling or detaches
the previous frame and releases the empty box. This keeps native call
depth constant without borrowing links across iterations.

After a cutoff, the remaining boxes still need to be freed. `dispose`
rotates left children upward and detaches each right child before
releasing its parent. It also handles subtrees beyond the requested
depth. Even immediate saturation can require work proportional to
the number of owned nodes.

The [specification](src/forest.spec.mkt) gives every visitor the same
two mathematical postconditions at every budget. The [proof](src/forest.proof.mkt)
accounts for the active subtree and all deferred siblings, bounds
unseen contributions, and justifies both saturation and swapping
child order. The decreasing work measure is erased in release code.
For a small-input cross-check, `forest::audit` modes 0, 1 and 2 compare
the visitors against a recursive teacher. Only this audit calls the
recursive implementation.

The return-value proofs and termination checks are source-level
guarantees. Constant native stack use also relies on the implementation
of box release. The cleanup loop allows `u64::MAX` iterations. Each
rotation promotes a previously unpromoted node and each release frees
one node. Twice the number of these multiword boxes fits in `u64` on
the tested 64-bit backend. This address-space argument is separate
from the source proofs.

## Run from the repository root

Put the Makoto 0.2 tools on your path. The commands use a disposable
package so release locks and local review policy stay outside the source
directory.

```sh
set -e
out="$(mktemp -d)"
pkg=examples/learn-stack-boxed
mkdir -p "$out/lib/bench"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$out/lib/"
cp -R "$pkg/bench/Kamotsu.toml" "$pkg/bench/src" "$out/lib/bench/"
kamotsu --package "$out/lib" check
kamotsu --package "$out/lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$out/lib" test --native

b="$out/lib/bench"
bin="$b/target/release/stackboxedbench"
printf '%s\n' '[capabilities]' 'allow = ["io", "time", "alloc"]' > "$b/Kotowari.toml"
kamotsu --package "$b" build --release --native-proofs --unreviewed
kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
(ulimit -s 512 && "$bin") > "$out/timings.txt"
cat "$out/timings.txt"
```

The [benchmark](bench/src/main.mkt) prepares owned trees before timing
and includes disposal in each timed visit. It checks both bytes and
rolling checksums for 16 alternating pairs per case. The deep cases
exercise a 131,072-level chain, immediate saturation, a depth cutoff
and mirrored trees with a saturating leaf opposite a long chain.
The two mirror cases compare `fast` to `right_first`. Other cases
compare `full` to `fast`.
