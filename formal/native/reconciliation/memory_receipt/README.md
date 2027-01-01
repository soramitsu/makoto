# Integrated MOPS and load-pair receipts

The [dispatch check](src/main.mkt) compares the independently parsed
LoadStore rows, misses and A64 routes. The generated final root arm must
be unconditional with the same target. The [MOPS dispatch
reader](../mops_dispatch/README.md) then checks 40 selectors and all
480 stage and size paths.

The [trial reader](src/memory.mkt) checks the identity and framing of the
[reference interpreter's packet](../mops_trials/README.md) before using
its setup expressions as Lean source. It requires contiguous ranges that
cover all three streams, checks the suite and setup references, and
renders 264 observations in 17 Lean theorems. The application submits
the first 1,536 programs to both profiles and the other 2,112 only to
the constrained profile.

The [process host](../integrated_proof.sh) runs the clean and monitored
executables for each request. It returns three byte strings per request
in schedule order, each prefixed by its little-endian 64-bit length.
Both state strings must equal the interpreter's states. The third string
must equal the monitored events. The reader uses
[`std::binary_frames`](../../../../std/binary_frames.spec.mkt) for framing
and [`std::binary_diff`](../../../../std/binary_diff.spec.mkt) for the
first mismatch. It reports the profile, trial number, 650-byte state
or 32-byte event record, byte offset and up to 16 bytes from each side.

The [choice reader](src/choices.mkt) binds the 37 guarded uses from
[`overlap_choices`](../overlap_choices/src/main.mkt), the 80-module closure,
the native links and all four evidence files. On a fresh run it checks
every reset reply, including the empty diagnostic stream. The kernel
reader independently validates the Lean logs before the final receipt.

## Reproduction

Use Kamotsu and makotoc from this checkout, jq, shasum and xz.

```sh
sh formal/native/reconciliation/memory_receipt/test.sh
```

Supply a frozen receipt executable as the first argument, or set
`MOPS_TRIALS` to reuse an existing trial generator. The fixture generates
the complete packet, checks all 5,184 replies and the Lean source, and
exercises the choice receipt on a small synthetic module inventory.
It rejects 27 edits. For production commands, see the [memory
qualification](../integrated-memory.md) and [load-pair
experiment](../semantics_choices.md). Both use
`integrated_proof.sh --run-memory`.

## Local comparison

The earlier C projection needed the [dispatch
adjustments](../mops_dispatch/README.md) and spacing changes at exception
jumps for the [setup reader](../mops_setup/README.md). The checks used
site labels regenerated from the 3,909 decoder records. Both readers
returned the same tables and both refused the older unmodified dispatch.
The archive comparison matched all 18 files on the reconstructed inputs.
The issued report identity rejected that reconstruction. Lean 4.30.0 and
leanchecker checked 50 declarations in six modules and Lean rejected all
14 false claims.

The local C objects used the two positive size choices, the nine
constraint rules for the policy object, and four accessors for the
option flags that the older projection reads directly. All four links
used the pinned runtime, with observation added only to the monitored
links. The old and new hosts ran all 5,184 pairs. The resulting
51,904,768 bytes, including lengths, agreed with the independent
interpreter. [The compressed fixture](replies.bin.xz) contains exactly
that stream. Both readers rejected 51 state and event changes.

The load-pair comparison used the two earlier paths with four locations
shifted back by two lines and a join table regenerated from the 3,909
decoder sites. Lean and leanchecker checked the 80-module closure,
reusing 68 byte-identical dispatch modules. The log audit covered
214 declarations. Lean refused nine false claims. The two object links
reproduced all ten reset trials. Both readers matched the five private
archive files, refused the original report pin, and rejected 50 reset
changes and six archive edits.

This reconstruction cannot reproduce the published model or executable
digests. The production profile and its required input identities remain
unchanged.
