# Linked guard obligations

The [failure flow host](../failure_flow.py) passes the observed artifact
hashes, ordered epilogues and normal-return records to Makoto. The linked
mode matches each epilogue to its six instruction words by name in reload
order. The typed mode checks the linked theorem and model hashes and emits
one Lean module per protected routine, covering every recorded theorem
variant. Both modes reject missing or duplicated sites. The host compiles
and independently checks each generated module before publishing the report.

From the repository root, run the fixture with the checkout's Kamotsu, jq
and shasum. It compares module hashes against the independent generators
on a two-entry example with reversed reload order and exercises changed
hashes, duplicate sites and missing entries.

```sh
sh formal/native/release/guard_goals/test.sh
```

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
