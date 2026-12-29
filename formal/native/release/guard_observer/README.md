# Independent guard observations

[The driver](../failure_flow.sh) runs the Makoto observer, the
[guard obligation generator](../guard_goals/README.md) and the
[failure-flow generator](../guard_inventory/README.md). It invokes Lean
and leanchecker for every generated module before publishing a report.
Use a Kamotsu built from this checkout, the pinned Lean toolchain,
jq, xxd and shasum.

[The reference decoder](src/reference.mkt) reconstructs the Darwin import
target, spill offset, register choices, page addresses and frame depth
from each routine's instructions and stack annotations. It does not call
the site decoder in guard_goals. Canary and reload replay compare both
decoders' complete lists of sites, including the order and symbols.
The guard inventory for reload and normal-return proofs is selected from
the bound Core names. The observer rejects duplicate and unexpected
entries before beginning proof generation.

From the repository root, exercise an archived routine, both Core
inventories, module names, source digests and 14 refusal cases with

```sh
sh formal/native/release/guard_observer/test.sh
```

For a full replay, set `image` and `core` to the linked library and its
Core JSON, `guards` to a disposable copy of the eight body proof groups
produced by `guard_package.py`, `control` to its matching control bounds
directory and `work` to a fresh directory. The normal-return mode reads
the reload proof from the same directory as the body groups.

```sh
run=formal/native/release/failure_flow.sh
sh "$run" --mode canaries "$image" "$work/canaries"
sh "$run" --mode reload "$image" "$core" "$guards/reload"
sh "$run" --mode bodies "$image" "$core" "$guards/bodies" "$guards"
sh "$run" --mode normal "$image" "$core" "$guards/normal" "$guards"
sh "$run" --mode flow "$image" "$work/flow" "$control" "$guards"
sh "$run" --mode linked "$work/flow" "$guards" "$control" "$work/linked"
sh "$run" --mode typed "$work/flow" "$work/linked" "$guards" "$control" "$work/typed"
```

On library `2b1150f4de4057b829f617219b8e24a08ff7dfcab16d70d21ad49e19c3a84e89`,
the observer found 33 guarded entries among 156 routines covering 11,288
instructions. Replay uses 25 canary edge batches, 23 failure-flow parts
and 33 normal-return modules covering 43 typed variants. The canary
receipt includes the verification sources used for that run. Its source
hashes change when a driver is ported.

The failure exclusion theorem assumes normal AArch64 execution, valid
return stacks and the Darwin memory-call contracts. It also requires a
stable process guard and preservation of the saved guard bytes at each
comparison. The body groups supply the corresponding conditional
footprint proofs.
