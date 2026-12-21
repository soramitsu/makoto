# A user stack and a separate handler stack

This example combines a [checked supervisor call](../transfers/README.md)
with [two descending memory regions](../../learn-stack-regions/README.md).
It works with normalized Makoto instruction rows and numeric addresses.
It does not invoke a privileged operation.

### Which inputs are measured and which are modeled?

[The user graph](src/main.mkt) projects the measured
`__os_unfair_lock_lock_slow` onto its 80-byte frame and one call to
`___ulock_wait2`. Rows 4–14 follow the installed arm64e wait wrapper
and rows 15–23 follow `_cerror_nocancel`, preserving their branches.
The supervisor call occurs at row 5. On success, execution skips the
16-byte error frame. The other branch saves the return link before
entering the error routine. The full lock graph in the [lock plan](../transfers/plans/lock.plan)
covers the remaining slow-path instructions and trap paths.

The seven handler rows are a **model**. A 48-byte frame calls a
32-byte leaf and both return. An actual supervisor-stack certificate
would require the deployed handler graph, all interrupt and nested
entry paths, the true stack addresses, protection settings and
independent evidence of the transfer ABI. The proof covers the
normalized SP displacements. It assumes distinct, correctly mapped
regions and excludes accesses outside the active frames.

### Check a placement

[`joint::admit`](src/joint.spec.mkt) takes both instruction graphs,
their per-row budgets, the user transfer tags, the selected PC and
the requested layout. It requires the checked user and handler
certificates and the full layout check. The [placement theorem](src/joint.proof.mkt)
composes `ports::separated` and `regions::prefix`. For any two matching
trace prefixes at this transfer the user displacement stays fixed,
both stack pointers remain representable and their active intervals
preserve the requested gap. A different handler or a different gate
requires its own check.

| Stack | Entry | Budget | Reserved interval |
| --- | ---: | ---: | --- |
| User | 4,096 | 96 | [4,000, 4,096) |
| Handler above | 4,240 | 80 | [4,160, 4,240) |
| Handler below | 3,936 | 80 | [3,856, 3,936) |

Either handler location leaves a 64-byte gap. The examples reject
moving either one byte closer, reducing either budget by one,
underflow, a nontransfer PC and an unknown hook. These are synthetic
addresses for byte-accurate arithmetic tests. Additional alignment
checks can be required by a deployment.

### Native benchmark

Each timed batch proposes 1,048,576 layouts and checks the result of
every query against the two address thresholds above. It also folds
the decisions and accepted addresses into a checksum. The baseline
calls `joint::admit` for each layout. Reuse checks the two graphs once
inside the timed batch and checks every layout separately. Reuse is
valid only for the exact same graphs, budgets, tags and transfer PC.
The benchmark alternates which method goes first.

Three launches under a 512 KiB shell stack limit matched on all 48
pairs. Median batch times were 555 ms for full checks and 4 ms for
reuse. The median of the paired ratios was 122.68×. Reuse was faster
in every pair, with substantial scheduling noise. Full batches took
228–906 ms and reuse took 2–98 ms. These timings measure repeated
assessment of proposed layouts, excluding any physical stack setup.

### Reproduction

Use the prebuilt Makoto 0.2 tools from the repository root.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
for part in stack-bound stack-regions stack-walk stack-walk/handlers; do
    pkg="$out/learn-$part"
    mkdir -p "$pkg"
    cp -R "examples/learn-$part/Kamotsu.toml" "examples/learn-$part/src" "$pkg/"
done
p="$out/learn-stack-walk/handlers"
kamotsu --package "$p" check
kamotsu --package "$p" proof-coverage --report "$out/coverage.json"
kamotsu --package "$p" test --native --sanitize --coverage-report "$out/pairs.info"
printf '%s\n' '[capabilities]' 'allow = ["io","time"]' > "$out/policy.toml"
bin="$p/target/release/stackpair"
kamotsu --package "$p" build --release --native-proofs --unreviewed
shasum -a 256 "$bin" "$bin.ofuda" > "$out/pair.sha256"
kamotsu --package "$p" verify --policy "$out/policy.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$p" build --release --locked --native-proofs --unreviewed
shasum -a 256 -c "$out/pair.sha256"
for trial in 1 2 3; do
    (ulimit -s 512 && "$bin") > "$out/pairs.$trial"
done
```

The local unreviewed S0 build and independent verifier replayed
2,634/2,634 obligations. A locked rebuild reproduced the executable
and Ofuda byte for byte. Interpreter, checked native, ASan and TSan
agreed across 162 examples including dependencies. Interpreter line
coverage was 58/78, including both executable lines of `joint.mkt`.
The native benchmark exercises the clock and output paths. Two
negative controls were rejected. One ignored the requested guard
during validation and the other claimed a one-byte larger gap.
