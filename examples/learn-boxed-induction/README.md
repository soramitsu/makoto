# Prove pruning in either order on boxed trees

A node contributes one byte of supply and one of demand. Each channel
saturates independently at 255. The [three visitors](src/forest.mkt)
are separate recursive programs. Call one directly or use the
`adaptive` selector.

| Function | Order | When it skips work |
| --- | --- | --- |
| `forest::full` | Left, then right | At depth zero or a missing child |
| `forest::fast` | Left, then right | Also at saturation of both channels before either child or after the left |
| `forest::right_first` | Right, then left | Also at saturation of both channels before either child or after the right |

`forest::adaptive` chooses once at the root. When there is another
level to visit and the root is still open, it inspects the right
child if present. If the child and root together can close both
channels, it calls `right_first`. Otherwise it calls `fast`.
The selector does no lookahead inside recursive calls. Its correctness
holds for either choice. A deeper saturating subtree can escape this
one-node test.

For example, suppose the root contributes `[3, 200]` and its left
child contributes `[4, 55]`. The partial result is `[7, 255]`.
A right child contributing `[5, 6]` must still be visited to reach
`[12, 255]`. With a right child of `[255, 255]` instead,
`right_first` can return immediately after that child.

The root is a `&Box<Tree>`. Each link is an `Option<Box<Tree>>`.
A budget of zero returns `[0, 0]`, one reads the root, and `u64::MAX`
covers the whole finite tree. The proof has no fixed observation window.
Execution uses stack space proportional to the path visited. For very
deep inputs use [iterative owned boxes](../learn-stack-boxed/README.md)
or [indexed nodes and a work stack](../learn-stack-visitors/README.md).

## What the proof establishes

[`forest::total`](src/forest.spec.mkt) defines the value of one channel
using both subtrees. Every recursive call consumes a level. Every
visitor must return both specified values for every tree and budget.
`forest::equivalent` calls all three plus the selector and has the unconditional
postcondition `ensures result`. It is a verification and test entry
point and executes four visits when called.

The [lemmas](src/forest.proof.mkt) connect the optional children to the
recurrence. `edge` proves that a missing child contributes zero and a
present child contributes its recursively specified value. `expand`
exposes the two terms at positive depth. The `bounded` induction
establishes that even an unvisited child contributes between 0 and 255.
`swap` and `reverse` then permit visiting the right subtree first.
Once a channel reaches 255 no subsequent contribution can change it.
Both must reach 255 to skip a child. No equality assumption about the
skipped subtrees is needed.

This is an all-input source proof under `makoto-linear/4`. It covers
the two returned bytes, with no claim about identical traversal cost,
stack exhaustion or memory allocation. The visitors borrow an existing
tree and allocate nothing. Compare with the [Core comparison](../learn-visitors/README.md)
for two packed implementations with matching child guards.

## Run from the repository root

Put the Makoto 0.2 tools on your path. The commands use a disposable
package so release locks and local review policy stay outside the source
directory.

```sh
set -e
out="$(mktemp -d)"
pkg=examples/learn-boxed-induction
mkdir -p "$out/lib/bench"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$out/lib/"
cp -R "$pkg/bench/Kamotsu.toml" "$pkg/bench/src" "$out/lib/bench/"
kamotsu --package "$out/lib" check
kamotsu --package "$out/lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$out/lib" test --native

b="$out/lib/bench"
bin="$b/target/release/boxedbench"
printf '%s\n' '[capabilities]' 'allow = ["io", "time", "alloc"]' > "$b/Kotowari.toml"
kamotsu --package "$b" build --release --native-proofs --unreviewed
kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
"$bin" > "$out/timings.txt"
cat "$out/timings.txt"
```

[The benchmark](bench/src/main.mkt) constructs trees outside timing,
checks expected results at several budgets and compares rolling checksums.
It alternates the first implementation over 16 pairs per workload.
The balanced shapes and the 257-node chain compare `full` with `fast`.
The two mirrored shapes compare `fast` with `right_first`. Each has
a saturating leaf on one side and a 63-node subtree on the other.
The `auto_left`, `auto_right` and `auto_unpruned` groups compare the
selector against static left-first traversal. They measure both the
benefit of a successful probe and the cost when it saves no work.
Divide `baseline_ms` by `candidate_ms` within each pair. A ratio above
one favors the candidate. Choose a fixed order when the same side
usually saturates first.
