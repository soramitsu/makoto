# Linked ARM64 stack annotations

Run from the repository root with a Kamotsu built from this checkout and
the pinned Lean toolchain on PATH.

```sh
sh formal/native/flow.sh --image "$image" --output "$out" --build "$modules"
sh formal/native/flow.sh --image "$image" --output "$view" --call-rank branches
FLOW_CHECK_LEAN=1 sh formal/native/linked_flow/test.sh
```

The driver reads the image once into a private file. The [image
reader](../image/) supplies checked instruction ranges, Darwin stubs and
probe sites. The lift proposes a stack depth for each instruction and
requires all words to be reachable. It computes a topological order of
the internal calls and tail transfers. An edge contributes the callee's
stack budget plus the caller's live stack bytes at the call. Each
routine's rank exceeds the ranks of its callees. A cycle fails the lift.

The lift builds balanced lookup tables for the budgets, ranks and changes
of stack depth. It keeps whole routines together in Lean batches of up to
450 words, or one larger routine. Each batch is independent. The driver
checks them with [Flow.lean](../Flow.lean) and `leanchecker` before writing
the JSON report. The optional `--build` directory receives the candidates
and compiled objects. Set `FLOW_WORKERS` to choose the number of concurrent
batches, which defaults to four. To reuse private builds, set
`MAKOTO_IMAGE_READER` and `MAKOTO_LINKED_FLOW` to their absolute paths.

The separate `--call-rank emit|branches|mutations` modes supply the
[call graph checker](../release/call_rank/) with observations. Only the
branch mode requires stack annotations. These views do not establish a
Flow proof.

## Entry points

* `linked_flow one ENV CODE` takes a JSON document with a routine
  `start`, all function `starts`, resolved `imports` as address/name pairs
  and stack `probes`. `CODE` contains the little-endian words. The result
  pairs proposed depths with counts for returns, direct and tail calls,
  stack probes and conditional branches. A null depth marks a dead word.
* `linked_flow batch ENV CODE` takes the same image information with
  `parts` describing the start and byte size of each consecutive range.
  A null row marks an unsupported routine.
* `linked_flow lift INDEX LINKAGE IMAGE DIR` generates fresh modules,
  a job list and a provisional report. Supply private, matching outputs
  from `image index` and `image linkage`. Use the shell driver for replay.

The fixture accepts an optional prebuilt executable as its first argument.
It checks a [55-word Text routine](../release/copy_paths/fixture/text.hex),
a three-routine call graph and its branch metadata, live stacks at return,
cycles, dead words and changed bindings. `FLOW_CHECK_LEAN=1` also replays
the eleven-word proof.
