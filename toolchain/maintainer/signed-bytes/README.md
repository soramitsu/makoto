# Shared signed byte vectors

The [window search](../../../examples/learn-minimize/README.md#search-signed-readings)
calls the original `window::drift` with a shared `Vec<i8>`. The compiler
and package tool have byte-pinned source inputs. Until the compiler
change has independent qualification, [build.sh](build.sh) applies the
[Makoto source changes](compiler.patch) to a private copy of
[`toolchain/src`](../../src). It checks the original frame against
[`seed.qualification`](../../seed.qualification) and the resulting frame
against the reviewed development digest. Neither check establishes a
source proof for signed vectors.

Run from the repository root with a bootstrapped seed, a C11 compiler
and `patch` available.

```sh
work=$(mktemp -d)
seed=${MAKOTO_SEED:-target/toolchain/makoto-seed}
sh toolchain/maintainer/signed-bytes/build.sh "$seed" "$work/dev" check
sh toolchain/signed-vector-test.sh "$work/dev/compiler" "$work/dev/checked"
sh toolchain/signed-view-test.sh "$work/dev/compiler" "$work/dev/checked"
sh toolchain/learn/big/build.sh "$seed" "$work/search" search "$work/dev"
```

The `sources` mode prepares the modules for the layout tool. The default
mode builds the compiler. The `check` mode also builds the runtime contract
checker and runs [the signed byte tests](test.sh). Use `SANITIZE=1` to
instrument the test programs on hosts with ASan and UBSan.

The element code is 60 (`i8`). The three collection codes are 16777510
for the local owner, 16777511 for the exclusive argument of `vec_push`
and `vec_try_reserve`, and 16777512 for a shared whole-vector parameter.
The owner uses the existing typed series storage. A shared call passes
a read-only view of that storage. The element retains signed scalar
range checks, including in companion examples. Slices, mutable parameters,
vector returns and implicit conversions from unsigned bytes are rejected.

To review changes, compare the six staged Makoto modules with their
originals and inspect the framed input. Regenerate the development patch
with one context line and relative paths under `a/` and `b/`. Recheck
the negative controls, the unchanged window examples and successive
compiler generations before accepting a new development digest. Keep
the release compiler, snapshot, proof profile and qualification pins
on their independently verified revision.
