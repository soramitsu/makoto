# CRC64 caller domains

The [Makoto checker](src/main.mkt) scans every mapped function for direct
branches and calls to the linked CRC64-XZ helper. It resolves callers through
the retained ABI table and the matching Core names. A branch back to the
helper's own first instruction stays inside the helper. A call to the same
address counts as a transfer.

The [frame interpreter](../../frame_trace/src/main.mkt) derives the public
path formulas. A [separate interpreter](../../frame_closed/src/main.mkt)
records the execution of closed fixtures. Makoto emits
the public obligations, binds the wrapper theorem to its instruction words
and checks which static calls have a private stack span. A claim of
unreachability requires that the closed execution skipped the instruction.
The report lists all transfers in PC order. The Lean module uses declaration
order so replay preserves the original evidence.

Use a matching release image and Core, a Kamotsu built from this checkout
and the pinned Lean tools. Start from the repository root.

```sh
release=formal/native/release
sh "$release/crc_loans/test.sh"
sh "$release/checksum_domains.sh" --image "$IMAGE" --core "$CORE" --out "$work/first"
sh "$release/checksum_domains.sh" --image "$IMAGE" --core "$CORE" \
    --out "$work/second" --replay "$work/first"
sh "$release/checksum_domains.sh" --image "$IMAGE" --core "$CORE" \
    --out "$work/wrapper" --helper "$HELPER_RECEIPT"
sh "$release/controls.sh" checksum "$IMAGE" "$CORE"
```

The small test pins the original inventory, public goals, wrapper,
fixture source and report on synthetic instruction bytes. It compares
the linked observation format with those direct inputs and rejects ten
changes to traces, public goals and replay evidence. The linked
check runs Lean, `leanchecker` and LRAT replay. Use `--refutations DIR` in
place of `--replay DIR` to reuse just the three SAT proofs. Both modes
require byte-identical regenerated CNF. Full replay also checks the
prior image, Core, helper, per-site effects and digests.

The linked library check scans 21 transfers, including the three public
loans. For each loan, the checker reconciles the interpreter's call PCs
with the independent scan. It regenerates the Lean statement and checks
its exact bytes before hashing the CNF and LRAT files. For a separate
wrapper check, supply the verified helper receipt from
`crc64_edges.sh --receipt "$HELPER_RECEIPT"` for the same image. The
wrapper check emits the slice theorem and its JSON entry record.
