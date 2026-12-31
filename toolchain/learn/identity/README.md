# Teacher identity and step counts

From a [bootstrapped checkout](../../README.md#start-without-rust), run
`PATH=/usr/bin:/bin sh toolchain/learn/identity/check.sh target/toolchain`.
For a library, use a [memory, bit-tree, discovery or numeric representation fit](../../../docs/learn.md#measure-a-record-reader)
with `--measure-core`.

## Review an existing Core image

```sh
work=$(mktemp -d)
sh toolchain/learn/identity/build.sh target/toolchain/makoto-seed "$work/identity" "$work/tests"
"$work/tests"
core=crates/makoto-core/tests/golden/norito.core.json
"$work/identity" digest "$core" 44
"$work/identity" model "$core" 44 > "$work/encoder-start.json"
"$work/identity" vector-model "$core" 44 > "$work/vector-start.json"
"$work/identity" vector-digest "$core" 44
"$work/identity" measure "$core" 154
sh toolchain/learn/identity/literal-check.sh "$work/identity" "$core" "$work"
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
* `pair CORE TEACHER TARGET [EXPECTED_TEACHER]` resolves two distinct
  qualified names in the same module. Both executable closures must be
  total and pure. The teacher cannot call the target, even indirectly or
  in a branch that no sample takes. Use the original Core to obtain the
  teacher pin, then supply that exact pin with the edited Core. On success
  the second call writes the JSON fields `teacher_model` and `candidate_model`
  without enclosing braces or a trailing newline. The package command
  checks Core admission, signatures and contracts separately.
* `vector-model` writes canonical `makoto.vector-model.v1` bytes.
  `vector-digest` prints the corresponding Core pin. Even a pure function
  has a separate vector pin because the format is part of the bytes.
  The projection retains declared `Alloc` effects and the exact heap
  operations `VecNew`, `VecTryReserve`, `VecPush`, `VecExtendFromSlice`,
  `VecCapacity`, `VecTruncate`, `VecReverse` and `VecPop`. It refuses any
  other intrinsic or effect anywhere in the reachable closure, including
  untaken branches. The pure commands still reject allocation and all
  intrinsics.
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
