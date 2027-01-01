# The call of the arithmetic checker

A native proof is accepted when the audited arithmetic checker returns
`true`. The Lean proofs about it use a model of the code around that call:
how the driver encodes the matrix, which limits the interpreter has, what a
frame and a word operation do, and how the driver reads the result. This
package compares the model with the production code in
`toolchain/nativeproof` and `toolchain/interp`.

```sh
bash formal/lean/audit/NativeProof/host_call/test.sh
bash formal/lean/audit/NativeProof/host_matrix.sh
bash formal/lean/audit/NativeProof/runtime_refinement/cases.sh
```

`KAMOTSU` selects the package compiler, `HOST_CALL` a finished reader. The
last two scripts also build the production driver with `MAKOTO_SEED`.

## What is compared

[reviewed.txt](reviewed.txt) has a digest for each reviewed function,
constant and record. It is taken over the tokens, so comments and layout do
not count. A `lift` line names an expression that is left out of the digest
and written into the model instead. A `holds` line counts a statement of a
function that is too long to be reviewed as a whole.

| Model | Lifted into | Script |
|---|---|---|
| matrix | [HostMatrixSource](../HostMatrixSource.lean) | [host_matrix.sh](../host_matrix.sh) |
| outcome | [RuntimeRefinementSource](../RuntimeRefinementSource.lean) | [runtime_refinement.sh](../runtime_refinement.sh) |
| entry | [RuntimeEntrySource](../RuntimeEntrySource.lean) | [runtime_entry.sh](../runtime_entry.sh) |
| frames | [FrameSource](../FrameSource.lean) | [runtime_frames.sh](../runtime_frames.sh) |
| word | [HostWordSource](../HostWordSource.lean) | [runtime_arithmetic.sh](../runtime_arithmetic.sh) |
| bits | [HostBitsSource](../HostBitsSource.lean) | [runtime_rvalues.sh](../runtime_rvalues.sh) |

[reach.mkt](src/reach.mkt) follows the modules that `np_kernel` uses and
finds every write to a setting of an interpreter. Only two are allowed: the
reset of the watched frame before a call, and the driver's choice to check
no contracts.

Each row of [changes.json](changes.json) changes one line of the source. A
`refused` row must be rejected, a `lifted` row must change the model it is
lifted into, and a `same` row must change nothing.

## What is run

[host_matrix.sh](../host_matrix.sh) runs the driver with a recorder in
place of the checker and compares each call with an independent encoder.
[cases.sh](../runtime_refinement/cases.sh) runs the driver with the audited
checker on five recorded calls. The recorded verdicts and step counts come
from the Rust interpreter of revision 48cecfbf. Each call must answer with
exactly that number of steps as its limit, and must stay open with one
step less. The last call needs three frames, so it is refused with two.

## After a change of the source

A digest says that the text is the reviewed one. When it fails, read the
change and decide whether the model still describes the code. Then print the
list with present digests and replace the old one:

```sh
bash formal/lean/audit/NativeProof/host_call/run.sh digests
```

A block of the interpreter can be a view of another block. Only `truth` and
`refinement_holds` evaluate a specification in a way
that makes views, and only for a subrange. The driver checks no contracts, and
the audited checker has no subrange, so a view never reaches the audited run.
For the same checker, `bind` always takes the first branch of a mutable loan:
each of its eight mutable loans is of a whole local.

A changed lift needs `--write` on its script, and the Lean proofs above it
have to be checked again.

## Record of revision 48cecfbf

The first version of these checks read the Rust interpreter. The packages
`runtime_arithmetic`, `runtime_rvalues`, `runtime_frames` and
`runtime_refinement` matched its source with reviewed fragments. They went
together with the Rust files they read. Nothing runs them any more. Their
results were:

* The word arithmetic for `u64` and `usize` agreed in six result and safety
  rows, and both reviewed revisions gave the same Lean definitions. The
  comparison with the earlier Python readers agreed on 21 arithmetic and 23
  comparison controls and on 428 blocks.
* The slot reader agreed on 17 accepted and 10 refused paths, the operation
  reader on 5 accepted and 22 refused ones.
* The release verifier replayed all 2,538 goals of the value reader, and the
  locked build reproduced the executable and the Ofuda byte for byte.
* 95 changes of the Rust source were refused or changed a model. The rows of
  [changes.json](changes.json) about the same property of `toolchain/interp`
  and `toolchain/nativeproof` replace them. Changes of Rust caches, panics,
  mutexes, atomics and module paths have no counterpart in Makoto.

[RuntimeWordSource](../RuntimeWordSource.lean) and
[RuntimeBitsSource](../RuntimeBitsSource.lean) are still the definitions
lifted from that revision. [HostWord](../HostWord.lean) proves that the
Makoto interpreter computes the same results.
