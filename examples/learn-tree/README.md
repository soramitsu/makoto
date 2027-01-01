# Learn from a binary tree

The [Makoto 0.2 record](src/tree.spec.mkt) has a byte reading and two owned
children of type `Option<Box<Tree>>`. The [teacher](src/tree.mkt) borrows
the tree and returns the root reading plus twice the left reading plus
the right reading. A missing child contributes zero.

## Fit and check the preview

[Bootstrap the self-hosted tools](../../toolchain/README.md), then run
these commands from the repository root.

```sh
out=$(mktemp -d)
sh toolchain/learn/general/learn.sh examples/learn-tree \
  --item tree::score --as tree::preview \
  --inputs examples/learn-tree/trees.json \
  --architecture auto --selection static --max-error 0 \
  --out "$out/package"
cat "$out/package/src/tree.mkt" "$out/package/learn.json"
```

The [16 observations](trees.json) contain leaves, one-sided trees and
trees with both children. The learner preserves the position of each child
by using a separate presence bit and value. For example, moving a child
with value 4 from left to right changes the score.

| Tree | `root.value` | `root.left?` | `root.left.value` | `root.right?` | `root.right.value` | Score |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Leaf | 3 | 0 | 0 | 0 | 0 | 3 |
| Left child | 3 | 1 | 4 | 0 | 0 | 11 |
| Right child | 3 | 0 | 0 | 1 | 4 | 7 |
| Both children | 3 | 1 | 4 | 1 | 5 | 16 |

These cases fit the affine weights `[1, 0, 2, 0, 1]`. The interpreter
checks both functions on all 16 inputs and runs the six package examples
before publishing the result. Inspect `model.active_features` and
`validation` in `learn.json`.

## Shape and proof limits

The learner takes the union of observed paths across rows. The [same input
rules](../learn-recursive/README.md#supply-other-records) apply to linked
lists and trees. The 16-column limit covers the union. A path absent from
one row gets zeros in that row. For a path absent from **all** rows the
generated function calls the teacher. The last example adds a grandchild
on the right and checks that the preview still returns 8.

Static selection measures agreement on the supplied inputs. It does not
run native timing or prove agreement on other trees. The separate legacy
proof checks the exact postcondition for arbitrary valid inputs. The
recursive record predicate covers all four combinations of absent and
present children. Each present child must satisfy that same predicate.
Records with three self links, indirect cycles, or two links to a refined
self type remain unsupported. This example uses a nonrecursive function
over recursive data. See [learn-fold](../learn-fold/README.md) to learn a
recursive function that uses descendants at every depth.

Use the package's native `makoto-linear/4` profile. The optional
`--lean-proofs` verifier currently rejects the generated declarations for
recursive records, including the single-link form.
