# Signed source audits

Run the entry points from `formal/lean/audit/NativeProof` with a matching
source closure, Ofuda, evidence directory and released Core. First verify
the archive with the verifier for its release. Build the imported Lean
modules as described in the [proof task list](../../../../../docs/native-proof-tasks.md).

```sh
bash countdown_domain.sh --package "$pkg" --archive "$ofuda"
bash recursive_domains.sh --package "$pkg" --archive "$ofuda" --inventory results.json
bash scoped_word.sh --package "$pkg" --archive "$ofuda"
bash quotient_core.sh --package "$pkg" --archive "$ofuda"
bash recursive_core.sh --package "$pkg" --archive "$ofuda"
bash nonrecursive_core.sh --package "$pkg" --archive "$ofuda"
```

Each entry point runs the observer of the proof checker and verifies the new
inventory against the archive through the independent `receipt_identity`
reader. The four Core audits also check the canonical bytes, artifact
name, length and both domain-separated digests before reading expressions.
The Lean modules are checked with warnings as errors and replayed with
`leanchecker`. The shell reports success only after checking all controls.
`--inventory` writes the per-site observations after the recursive proofs
and their expected refusals have passed.

The shell builds the Makoto packages in temporary directories with
`KAMOTSU` or the active `kamotsu`. To reuse frozen executables, set
`SCALAR_SOURCES`, `EMITTED_DOMAINS` and `RECEIPT_IDENTITY` to their
respective paths. Use `--harness FILE` for a compiled observer and
`--lean-bin DIR --lean-path DIR` for an isolated Lean installation.

## Independent checks

The countdown reader reconstructs the statement from the observer's raw
syntax and binder positions. The recursive declaration reader extracts
the printed guard, rank, defaults, call sites and operand text. It checks
the ordered termination goals and generates theorems for the guarded
equations. The scoped reader for the word and quotient examples reads
the typed Core independently of the general Core projection. The general
projection rebuilds every argument in its lexical scope, restricts
short-circuit calls to their reached branch and checks all nonrecursive
callees for an acyclic definition order.

Run `bash emitted_domains/test.sh` from the audit directory to test the
readers without an archive. The reduced fixture retains 17 functions and
their type table from the 2,747-goal Norito release. It omits spans and
unused metadata, renumbers the function slots and keeps ten termination
statements. Its manifest contains just the metadata needed to exercise
the readers. The expected SHA-256 values came from the original Python
generators for all 17 proof and control modules. The test also changes
the inventory and Core, first retaining the original digests and then
recomputing them independently to exercise the scoped readers. This
fixture checks extraction and printing. Use the full entry points above
to check the signed release and replay the generated proofs.
