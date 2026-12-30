# Guard body proofs

The [guard driver](../failure_flow.sh) binds the Core function ranges
to a linked image with the [independent guard observer](../guard_observer/README.md).
The body checker requests a decoding at each guarded address using its
Core function index. The [inventory checker](../guard_inventory/README.md)
receives those declarations in instruction order, a second index ordered
by name and the entire linked instruction stream.

[The body groups](groups.json) give the namespace, report name, source
file, digest field and number of claims used for each family. The
checker requires every report to name the supplied image. For the SHA
updates, it also checks the Core identity, verifies the original
incoming loan modules against the linked caller words and reconstructs
the complete update proofs from the observed sites and instructions.
It compares both the emitted modules and the recorded writes.

Run the small fixture with a Kamotsu built from this checkout, jq, xxd
and shasum. It replays an archived SHA update and then exercises the
archive reader with synthetic reports for the seven other groups.
Six changes to the ranges, calls, context, proof, loan report and
caller words must fail.

```sh
sh formal/native/release/guard_bodies/test.sh
```

For complete proof replay, use the pinned Lean toolchain, the image
and Core JSON, and the eight body groups from a matching
`guard_package.sh` archive.

```sh
sh formal/native/release/failure_flow.sh --mode bodies "$image" "$core" "$out" "$guards"
```

On image `2b1150f4de4057b829f617219b8e24a08ff7dfcab16d70d21ad49e19c3a84e89`,
the aggregate theorem combines 133 inventory claims and 123 body claims
over 33 routines and 11,288 instructions. Each constituent theorem keeps
its own stack, ABI, loan and instruction-model hypotheses. Replay checks
the generated file with Lean and leanchecker. The report records the
elapsed time for the current run.
