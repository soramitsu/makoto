# Teacher identity and step counts

From a [bootstrapped checkout](../../README.md#start-without-rust), run
`PATH=/usr/bin:/bin sh toolchain/learn/identity/check.sh target/toolchain`.
For a library, use the [memory or bit-tree command](../../../docs/learn.md#measure-a-record-reader)
with `--measure-core`.

## Review an existing Core image

```sh
work=$(mktemp -d)
sh toolchain/learn/identity/build.sh target/toolchain/makoto-seed "$work/identity"
core=crates/makoto-core/tests/golden/norito.core.json
"$work/identity" digest "$core" 44
"$work/identity" model "$core" 44 > "$work/encoder-start.json"
"$work/identity" measure "$core" 154
```

Supply an already validated Core program and the zero-based function
index. These commands do not load source packages or verify certificates.
Use [the stored-program reader](../../core/README.md) for a whole 0.1
program and [the review example](../../../libraries/studies/host-callers/contracts/README.md#pure-models-for-all-admissible-inputs)
to compare several roots with reviewed definitions.

* `model` writes canonical `makoto.contract-model.v1` bytes without a
  trailing newline. Function zero is the requested root. The [walker](src/graph.mkt)
  renumbers reachable declarations in encounter order. It visits both
  branches even if a sample follows only one. It drops ghost code and
  normalizes locations.
* `digest` prints the SHA-256 pin for those bytes with the Core domain
  prefix. A change to a reachable type or callee can change the pin.
* `review IMAGE [DIRECTORY]` takes one qualified name per input line and
  prints sorted name and digest pairs separated by tabs. Supply an existing
  directory to save each model under its digest.
* `measure` prints the pin and statement count for one successful call.
  It refuses branches, loops, recursive calls, erased statements and
  other unsupported instructions. The [counter](src/steps.mkt) counts
  each call site separately and checks the limits of 2,000 frames and
  10,000,000 steps per call.

## Collect validation totals

The [library adapter](../memory/wide/learn.sh) checks the locked package
before passing the same source stream to the [reader](lower/main.mkt).
The reader accepts a projection or a chain of up to 64 functions ending
in a projection. The adapter checks the original teacher again after
replacing the target, then measures the emitted body.

The internal `account` operation combines both rooted programs with a
completed validation report. It requires exact agreement on the training,
random and boundary panels. Only the adapter runs the panels and the
package tests. Supplying a report directly cannot demonstrate that the
functions were executed or that a postcondition holds.
