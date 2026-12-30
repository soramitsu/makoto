# Linked SHA call arguments

The `loans` mode of [the linked SHA driver](../sha_loans.sh) uses
this Makoto package to check the state and block ranges passed to each
linked compressor. The `linked` commands observe the Core parameter types, stack
depths and linked bytes. The driver stages the modules in a private directory and checks them
with the pinned Lean installation and `leanchecker` before publishing the
proofs and their hashes.

* `scan` walks every linked instruction and records the relative calls
  to both compressor entry points. The generated inventory packs up to
  24 words per theorem. Lean recomputes the incoming edges for each
  chunk.
* `caller` decodes those calls again in the caller body, checks the
  observed call list, finds the frame setup and restore, and resolves
  both stack operands. The generated proofs check every reached frame
  and require aligned, disjoint state and block ranges. The SHA-256
  updater includes five changes to the argument and frame assumptions.

The host's `domains` mode checks calls to the finalizers, digests and
schema hash. The [independent register and memory interpreter](../../sha_wrappers/src/machine.mkt)
records argument values as each caller executes. The [call scan](../../sha_wrappers/src/main.mkt)
reads every function and requires the same sites, callers and destinations.
The independent `sha_loans` checker builds the
proofs and checks that the observed calls cover the linked image.

* `abi` resolves the Core type indices, checks the two context layouts
  and four algorithm tags, and requires all six callee signatures.
* `domains` emits a separate proposition and theorem per observed call
  case. The assumptions include the symbolic output capacity for an
  incorrect-width call. Each writable range must be disjoint from
  every other nonempty argument range.
* `transfers` scans the linked bytes in three pairs of callee addresses
  and checks the 26 call sites against the observer. The host applies
  the four proposed instruction changes to private image copies. Three
  must fail during execution for the expected reason. For the fourth,
  `alias` emits a Lean proof that the result overlaps the context.
* `report` groups the cases by linked call and records the hashes of
  both proof sources. On the archived release, 33 distinct cases cover
  all 26 calls and the incoming-edge proof covers 11,288 instructions.

Run the tests with a Kamotsu built from this checkout. They cover the
generated proofs and 32 rejected inputs, including seven changes to the
linked observation, caller records and proposed instruction edits.
The full replay requires a release image, its matching Core and a
disposable output directory.

```sh
sh formal/native/release/sha_loans/test.sh
sh formal/native/release/sha_loans.sh loans "$image" "$core" "$work/loans"
sh formal/native/release/sha_loans.sh domains "$image" "$core" "$work/domains"
```

The host writes `composition.json`, `ShaLoanInventory.lean` and a
`ShaLoansAt<pc>.lean` proof per caller. The [closed SHA fixture
proofs](../sha_ranks/README.md) also use the caller generator and bind
the emitted frame to the same raw words. The `domains` command writes
`domains.json`, `FinalizerDomains.lean` and `FinalizerTransfers.lean`.
Pass that directory as the domains argument for the
[digest and fixture replays](../sha_ranks/README.md).
