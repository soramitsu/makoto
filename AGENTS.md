# Working on Makoto

## Write Makoto in Makoto

**The goal is zero Rust code in this repository.** Implement the compiler,
package manager, verifier, libraries, tools, tests and benchmarks in Makoto
(`.mkt`). This applies to bug fixes, performance work, security hardening,
delegated tasks and requests to “keep going.”

- Check the [Rust retirement tracker](docs/rust-retirement.md) for the
  next port. Update the inventory, callers and verification evidence when
  you retire a component.
- Start with the [self-hosted toolchain](toolchain/README.md). Before editing
  or delegating, identify the `.mkt` entry point and the test that exercises
  it. Look in [the compiler](toolchain/src/compiler.mkt),
  [package driver](toolchain/tools/package.mkt),
  [source checker](toolchain/tools/source.mkt),
  [proof search](toolchain/tools/search.mkt), `std/` or `libraries/`.
- Treat remaining Rust as legacy code to retire. Do not add, modify,
  optimize or generate Rust. This includes `.rs` files, embedded snippets,
  templates, temporary test helpers and benchmark drivers. Do not add
  Cargo dependencies or fall back to Cargo or `rustc`.
- When a capability exists only in Rust, implement it in Makoto, check
  successful results and refusals, switch callers and documentation, then
  remove the superseded implementation and its build dependencies. Preserve
  independent test references. If a port is blocked, identify the missing
  capability and the affected callers. Never silently switch back to Rust.
- Inspect individual files before removal. `crates/` also contains Makoto
  fixtures and the [arithmetic checker](crates/kamotsu/src/native_proof/kernel.mkt)
  used by the self-hosted build. Preserve unrelated worktree edits.
- When porting a Python tool, put reusable operations in `std/`, compare
  native output and failure cases with the original, then update callers
  and documentation. See the [graph fixture](examples/learn-function-table/fixture/src/main.mkt)
  and [pixel generator](examples/metal-map/data/src/main.mkt).
- Use existing shell scripts for build and test orchestration. The C11
  seed is generated from Makoto. Change the Makoto source and regenerate
  it through the documented process.

## Verify the Makoto implementation

Run focused tests for the changed path. For a clean bootstrap from the
pinned snapshot, run from the repository root on a supported POSIX host
with the system C11 compiler available.

```sh
PATH=/usr/bin:/bin sh toolchain/bootstrap.sh --snapshot
gzip -dc toolchain/seed.c.gz | cmp - target/toolchain/makoto-seed.c
```

When compiler changes affect generated C, use `sh toolchain/bootstrap.sh --seed PATH`
with a known previous Makoto executable to compare successive generations.
Keep the snapshot and qualification checks intact. For source proof changes,
run `sh toolchain/source-test.sh "$PWD/target/toolchain"` with the rebuilt tools.
Use `sh toolchain/kit.sh` to test a standalone distribution.

For optimization work, measure the changed Makoto path before and after on
the same inputs. Compare outputs, diagnostics and exit status. Report the
toolchain and tests actually run. Rust benchmark or test results cannot
establish Makoto performance or correctness. Review the final diff and
untracked files. The only Rust changes in your work should be deletions.

## Native source proofs

Keep proof search independent of verification. Replay serialized evidence
against the checked source. Unsupported rules and exhausted bounds must leave
the obligation open. Never weaken a proof, pin or negative test to complete
a port.

### Legacy Kamotsu qualification reference

The notes below describe existing certificates and their original checks.
Use them to preserve compatibility during migration. References to Rust,
Cargo and Kamotsu describe the legacy workflow only. They do not authorize
Rust development or replace the self-hosted checks above.

Start with [the native proof task list](docs/native-proof-tasks.md). Keep each milestone's reproduction command, measured coverage, and first open proof families there. Run the seven acceptance fixtures and `libraries/norito` when changing the goal translation or proof rules. The binary example in `examples/norito` has a different goal list. If a linked library has local edits, use `git archive` at each revision in `libraries/export-sources.toml` to populate three sibling directories for the pinned Norito run.

- Ukehi regenerates the goal from the checked program. Witnesses contain weights for that goal's counterexample branches. Keep proof search independent of verification. Every successful production must replay its serialized evidence through the same checker used by `kamotsu verify`.
- The linear arithmetic checker is embedded Makoto source in `crates/kamotsu/src/native_proof/kernel.mkt`. The goal translation, wire decoder, front end and interpreter under `toolchain/` are also trusted in this bootstrap. Treat a change to any of them as a change to what a native certificate establishes.
- The checker runs only a kernel whose canonical Core has the digest in `toolchain/nativeproof/np_audited.mkt`. The maintainer review uses the candidate Core, arithmetic and mutation results from `formal/lean/audit/NativeProof/core_witness.sh`. Preserve the reviewed identity and the local digest check when porting. Never edit the pin to make a test pass.
- Give a new proof interpretation its own profile identity. Exercise the supported goal, a false goal, malformed evidence, and a build and verify round trip with the Lean installation hidden. Unsupported rules or exhausted bounds must leave the obligation open.
- Keep the [independent soundness audit](docs/native-proof-soundness.md) and the [ARM64 qualification inventory](docs/arm64-qualification-inventory.md) in view when reporting what replay establishes.
- When qualifying changes in a shared checkout, freeze the source and use one immutable executable for each release, verify and locked rebuild sequence. The native Ofuda records the toolchain build fingerprint. Replacing the executable mid-test changes that fingerprint. Keep build outputs separate for each frozen source tree to avoid mixing proof libraries from different checkouts.
- For direct source lowering, use the [raw formula proof](formal/lean/audit/NativeProof/RawAffineGoal.lean) and [binder trace](formal/lean/audit/NativeProof/BinderTrace.lean) to identify which input assumptions still need a proof. Preserve the cases of `toolchain/nativeproof/check.sh` and the independent comparisons of actual graphs, signed rows and changed inputs in `formal/lean/audit/NativeProof/check.sh`.
- For a mixed scalar goal, run the [receipt audit](formal/lean/audit/NativeProof/mixed_receipt.sh) to connect the real release bytes, ordered raw Ukehi declarations, original premises and embedded checker. The [direct receipt theorem](formal/lean/audit/NativeProof/MixedReceipt.lean) describes its assumptions. Run `lake env bash audit/NativeProof/observer.sh sparse_goal --mutations` from `formal/lean` to compare the production matrices and witness verdicts.
- For a bounds-selector witness, check that interval inference establishes the original claim before replaying the constant contradiction matrix. The [bounds receipt audit](formal/lean/audit/NativeProof/bounds_receipt.sh) checks a release, a false source edit and changed bytes. The [guarded branch audit](formal/lean/audit/NativeProof/branch_execution.sh) derives the premises from compiled Core and checks the assertion for every pair of signed 32-bit inputs.
- A pruned witness names branch prefixes by traversal ordinal. Check the exact cut list against the prepared goal, then establish how its claim and hypotheses follow from the original goal. The [source correspondence check](formal/lean/audit/NativeProof/PreparedRenaming.lean) covers scalar renaming, declaration reordering and dropped hypotheses. The [recursive argument check](formal/lean/audit/NativeProof/CountdownArguments.lean) uses the original branch and operand at each reached scalar countdown site.
- When the Ukehi statement printer changes, run `bash formal/lean/audit/NativeProof/statement_syntax.sh --controls` and repeat with `--package PATH --ofuda FILE` for the affected releases. The observer exports raw syntax and binder spellings. The independent printer reconstructs every statement and the qualification recomputes its released identity. For changes to a carrier spelling or an infix operator, run `bash lowering.sh statement_carriers --mutations` from this audit directory with the Lean modules built.
- Compare the independent typed certificate reader with the production schema using `bash formal/lean/audit/NativeProof/evidence_read.sh`. Add `--ofuda FILE` for each archived release. Run `bash canonical_strings.sh --mutations` in the same directory after changing the canonical string writer. This checks every Unicode scalar. The receipt audit checks wire decoding and canonical bytes. Run the matching verifier to check the source proof.
- For scalar loop changes, run `bash formal/lean/audit/NativeProof/loop_execution.sh`. It checks the compiled guard, reached assignment and exit assertion against five original obligations, including independent native release verification. For signed writer postconditions run `bash contextual_receipt.sh --package PATH --ofuda FILE`. The same arguments to `bash contextual_closed.sh` check every closed contextual example against the published definitions and decoded witness.
- For signed Norito scalar bounds, run `bash signed_bounds.sh`, `bash raw_bound_facts.sh` and `bash length_bounds.sh` in `formal/lean/audit/NativeProof` with `--package PATH --ofuda FILE`. To check a recursive declaration’s emitted domain, return equations and decreasing argument, run `bash countdown_domain.sh --package PATH --archive FILE`. For all emitted recursive declarations, run `bash recursive_domains.sh --package PATH --archive FILE --inventory results.json`. Run `bash scoped_word.sh --package PATH --archive FILE` to connect the scoped argument and full return equation of `frame::word` to the signed Core artifact. Run `bash recursive_core.sh --package PATH --archive FILE` for every signed recursive function and call site, including the off-domain result and return equation. Run `bash nonrecursive_core.sh` with the same arguments to check the remaining definition equations, including every nonrecursive callee. Supply the exact source closure behind the archived release.
- For a cross-profile qualification, run `bash formal/lean/audit/NativeProof/cross_profile.sh` with each release’s matching verifier against the same source package. The audit binds the accepted receipts to their Ofuda bytes and checks every original proposition in order. Use `--selector-report FILE --mutations` to check the reference proof type for each obligation. For the older signed revision, `bash formal/lean/audit/NativeProof/historical_lean_candidates.sh` reproduces the cache of untrusted candidate terms. Recheck them with the matching Saniwa verifier as described in the task list.
- Exercise user-facing benchmark modes that add source contracts. The scalar and paired `examples/norito/benchmark/parallel.py --makotoc PATH --prove-result` cases generate different preservation goals. The String and Receipt modes of `typed.py --makotoc PATH --release` generate their own linked packages. Supply the matching package compiler, use the declared native profile and run with Lean and elan outside the tool path. The default self-hosted runtime checks cannot qualify a release.
- To investigate one Norito routine, run `kamotsu --package <disposable-norito-copy> prove --native-proofs --item <module::item>`. Record the item result separately from the full pinned `proof-coverage` report. A component witness alone does not establish the package release gate.
- Compare complete coverage reports by obligation ID. An increase in the total can conceal a previously accepted obligation that has reopened. The signed Norito release gate and pinned source revisions are in the task list.
- The signed Norito regressions in `toolchain/package-tests/proof-norito.sh` and `proof-norito-examples.sh` cover both signed revisions. Run them with `LONG=1`. Preserve the assumption ledger, ordinary compiler, independent verifier, locked artifact and witness bytes, and negative controls. Zero open goals alone do not establish signed release qualification.
- Use temporary package copies for release and mutation tests. Release commands update package locks and publish artifacts. `kamotsu proof-coverage` measures the current corpus without updating its lock.

Saniwa-specific tests select `saniwa/0.1` explicitly when they inspect Lean proof terms, scripts, or definition-admission diagnostics. Exercise an unlocked manifest with no profile when testing the native default.

Newly scaffolded projects select the native profile in `Kamotsu.toml`. An unlocked package without a profile also uses the embedded checker. A recognized lock takes precedence over the manifest setting. Use `--native-proofs` for the first native release of an existing Lean-locked example. The trusted translation and supported recursive schemas are specified in [Appendix A3](kotowari/A3-native-linear.md).
