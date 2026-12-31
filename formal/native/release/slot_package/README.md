# Saved return-address bytes

Use a Kamotsu built from the checkout, jq and the Lean toolchain pinned
under `formal/lean`. Start with the linked Darwin arm64 image, its Core
and the [guard archive](../guard_entries/README.md) for that image.
Run the complete qualification in an empty output directory.

```sh
driver=formal/native/release/link_slot_memory_package.sh
sh "$driver" "$image" "$core" "$guards" "$out" \
  --release "$release/release.json" --progress "$progress" --require-complete
sh formal/native/release/slot_package/test.sh
```

The [Makoto checker](src/main.mkt) reads the guard sources and report
hashes, extracts the write windows and checks the sources of the
specialized saved-byte claims. The compressor pass uses the separate
Lean decoder, then checks the base, each numbered checkpoint, its
imports and the machine code digest. Both altered store destinations
must pass their mutation checks. To exercise these stages separately,
provide the [direct stack archive](../link_marks/README.md) for the
compressor check.

```sh
sh "$driver" --loans-only "$image" "$guards" "$work/loans"
sh "$driver" --compressors-only "$image" "$core" "$direct" "$work/compressor-physical"
```

The [report list](reports.json) identifies 19 inputs. The [address
collector](src/stores.mkt) counts each indirect store once, even if
several of the [14 groups](groups.json) establish its footprint. A
claim for a PC outside the direct inventory fails. Uncovered stores
remain visible in each routine's `remaining` list. The four summary
counts give the number of routines, covered and open indirect stores,
and open stores in routines that save the incoming return address.
`--require-complete` fails if any indirect store or fixed-size ABI
argument is open. It leaves the report for inspection.

On the linked image beginning `2b1150f4`, all 726 indirect store PCs
across 156 routines were covered, with 87 fixed-size argument windows
at 81 calls. Six calls needed two argument windows. These checks assume
normal execution and the input, writable-loan and callee conditions of
the individual theorems.

`--release` compares the release report to the sibling build, library,
canonical Core and complete Ofuda summary. It accepts one extra final
newline in emitted Core. Run the matching verifier separately to replay
the source proof. `--progress` reruns the physical call-window join
against the progress directory containing `physical-returns/`.

To recompute the inventory from existing evidence, pass
`--summary-only` with the same paths. This mode checks receipt
identities, the linked code, the recorded proof dependencies and
coverage. It does not regenerate the constituent Lean proofs. Use the
full command for qualification. The standalone fixture uses synthetic
inputs for both success and refusal cases and requires no release image.
