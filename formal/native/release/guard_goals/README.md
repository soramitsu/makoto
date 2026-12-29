# Linked guard obligations

The [failure flow host](../failure_flow.py) passes the observed artifact
hashes, ordered epilogues and normal-return records to Makoto. The linked
mode matches each epilogue to its six instruction words by name in reload
order. The typed mode checks the linked theorem and model hashes and emits
one Lean module per protected routine, covering every recorded theorem
variant. Both modes reject missing or duplicated sites. The host compiles
and independently checks each generated module before publishing the report.

## Canary sites and linked words

The [Makoto decoder](src/sites.mkt) checks the two loads of the Darwin
process guard against a single loader binding, reconstructs the FP-relative
spill and checks the frame depth. It recognizes both epilogue load orders.
The host compares the complete list of sites with an independent register
decoder. The Lean proofs check instruction effects, control-flow edges and
all direct stores through FP or SP between each save and comparison.
The normal result still assumes that the process guard stays stable and
that indirect writes and callees preserve the saved bytes.

On the linked library with SHA-256
`2b1150f4de4057b829f617219b8e24a08ff7dfcab16d70d21ad49e19c3a84e89`,
the generator covered 156 routines and 11,288 instructions in 25 batches.
It identified 33 guarded entries and 500 direct stores, and generated nine
negative controls. The `sequence` mode emits the same per-site Lean
declarations for the body inventory and reload proofs.

From the repository root, run the fixture with this checkout's Kamotsu,
jq, xxd and shasum. It checks both load orders and rejects sixteen
changes to the observed layout and instruction stream. The linked and
typed cases cover reversed reload order, changed hashes, duplicate sites
and missing entries. Use the pinned Lean toolchain for independent replay.

```sh
GUARD_GOALS_CHECK_LEAN=1 sh formal/native/release/guard_goals/test.sh
python3 -B formal/native/release/failure_flow.py --mode canaries "$image" "$work/canaries"
```

## Linked and typed guards

To run the proofs with existing artifacts, use the directories produced
by the release library progress driver. `guards` is its archived proofs
directory containing `normal` and `reload`. `flow` contains the accepted
`FailureExcluded.lean` and `control` contains the control bounds modules.

```sh
python3 -B formal/native/release/failure_flow.py --mode linked "$flow" "$guards" "$control" "$work/linked"
python3 -B formal/native/release/failure_flow.py --mode typed "$flow" "$work/linked" "$guards" "$control" "$work/typed"
```

## Reload and normal-return proofs

The `reload` mode takes the signed frame displacement, actual frame and
stack depths, canary address, save, comparison, branch and failure sites.
It emits one post-body theorem for each protected entry. The `normal` mode
binds these sites to the body proofs of the eight observer families. It
emits the normal-branch theorems in family order and uses the original
reload index for each routine. The host still decodes the actual image,
supplies independent instruction semantics and invokes Lean and leanchecker.

```sh
python3 -B formal/native/release/guard_package.py "$image" "$core" "$work/reload" --mode reload
python3 -B formal/native/release/guard_package.py "$image" "$core" "$work/normal" --mode normal --proofs "$guards"
```

The second command expects an existing guard proof directory with the
eight body groups and `reload`. The package test above includes one site
per family in [body-observations.json](body-observations.json), combining
release instruction observations with representative footprints. The
expected module hashes came from the independent generators. On the
release image with SHA-256
`7d46fe7a4e7144d98399eb103f6a0c0c2c9e2b92cea69ee861d52e2e8c00848d`,
the complete reload proof covered 33 entries. Lean and leanchecker accepted
the generated source with SHA-256
`6e97d3a095f9e227bc323e0321b1a421f49a46eab9ffa79936e236328af03d17`.
