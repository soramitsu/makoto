# CRC64 caller domains

The [Makoto checker](src/main.mkt) scans every mapped function for direct
branches and calls to the linked CRC64-XZ helper. It resolves callers through
the retained ABI table and the matching Core names. A branch back to the
helper's own first instruction stays inside the helper. A call to the same
address counts as a transfer.

The [frame interpreter](../checksum_domains.py) derives the public path
formulas and records closed fixture execution independently. Makoto emits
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
python3 -B "$release/checksum_domains.py" --image "$IMAGE" --core "$CORE" --out "$work/first"
python3 -B "$release/checksum_domains.py" --image "$IMAGE" --core "$CORE" \
    --out "$work/second" --replay "$work/first"
sh "$release/controls.sh" checksum "$IMAGE" "$CORE"
```

The small test pins the original inventory, public goals, wrapper and
fixture source, and report on synthetic instruction bytes. The linked
check runs Lean, `leanchecker` and LRAT replay. Use `--refutations DIR` in
place of `--replay DIR` to reuse just the three SAT proofs. Both modes
require byte-identical regenerated CNF. Full replay also checks the
prior image, Core, helper, per-site effects and digests.
