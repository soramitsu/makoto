# Kamotsu package management and reproducible builds

**Design proposal · 4 December 2026**

Kamotsu can inspect a local source graph, build individual workspace roots, explain the latest build of each root, share native proof witnesses across checkouts, resolve version ranges against a reviewed registry index, and reproduce a release from its bundled Git sources. The [toolchain reference](../../kotowari/05-toolchain.md) describes the available commands.

Give every Makoto package an inspectable build plan. Building a package alone or alongside another workspace member should select the same sources, grant the same capabilities, and produce the same proof obligations for that package. A developer should be able to ask which manifest selected a dependency, why a change triggered proof search, and what a dependency update would change before committing to it.

The Iroha checkout used for the final manifest comparison had **25 packages and 45 direct dependency edges**. A developer testing a SHA-2 change can run `kamotsu why sha2` to see how Iroha uses the library. That checkout had 21 paths, including a direct declaration and one through `norito`. Each edge points back to its declaring manifest. The compiler follows those same edges to check each library with its own transitive dependencies. [Library sources](../../libraries/README.md) · [Package graph](../../crates/kamotsu/src/package/graph.rs) · [Local compiler and linker](../../crates/kamotsu/src/package/local.rs)

## What to learn from Cargo

| Where developers encounter friction | Decision for Kamotsu |
| --- | --- |
| Selecting two Cargo workspace members together can enable more features on a shared dependency than selecting either member alone. A contributor supplied a small reproducer. Cargo already isolates several dependency kinds and has explored per-package feature unification on nightly. [Issue #4463](https://github.com/rust-lang/cargo/issues/4463) · [Resolver rules](https://doc.rust-lang.org/cargo/reference/resolver.html#features) · [Per-package experiment](https://doc.rust-lang.org/cargo/reference/unstable.html#feature-unification) | Plan each requested root independently. A workspace schedules the resulting plans and shares identical work. Building two configurations can cost more, but each published package has the configuration its author tested. |
| Cargo's own local-fix example requires checking whether the resolver picked the patched checkout. Its version affects selection, and an existing lock can require a precise update. [Cargo's worked example](https://doc.rust-lang.org/cargo/reference/overriding-dependencies.html#testing-a-bugfix) | An explicit local replacement must select that checkout on every matching edge in the root or return a conflict before testing. Display the selected content digest. |
| Cargo documents that `cargo tree` approximates the graph used by a build or test. Its rebuild FAQ asks developers to enable fingerprint logging during the unexpected rebuild. Experimental build analysis records reasons for later inspection. [Cargo tree](https://doc.rust-lang.org/cargo/commands/cargo-tree.html#feature-unification) · [Rebuild FAQ](https://doc.rust-lang.org/cargo/faq.html#why-is-cargo-rebuilding-my-code) · [Build analysis](https://doc.rust-lang.org/cargo/reference/unstable.html#build-analysis) | Use one graph for inspection and execution. Retain the inputs and reason for each executed step, so the next morning's diagnosis can use yesterday's run. |
| Workspace-local build directories duplicate work and consume disk across checkouts. The Cargo team identifies both costs in its cross-workspace cache project. [Rust project goal](https://goals.rust-lang.org/2026/cargo-cross-workspace-cache.html) | Share immutable source objects and proof witnesses by content across worktrees. Keep replay, release reproduction, and publication tied to the root being built. |
| Cargo build scripts can generate source and discover native libraries. Authors communicate change triggers to Cargo, which documents timestamp-based detection for declared file paths. Rust's sandboxing project describes the additional filesystem, network, and process inputs a script can observe. [Build script contract](https://doc.rust-lang.org/cargo/reference/build-scripts.html#change-detection) · [Sandboxing rationale](https://goals.rust-lang.org/2024h2/sandboxed-build-script.html) | Keep package loading declarative. For occasional generators, ship their output as ordinary checked source. Packages that require generation can pin a Wasm tool, declare its inputs and outputs, and have the compiler replay it before consuming the sources. |

## What the developer sees

The paths in this abbreviated example come from the Iroha verification below. Registry updates also use the compiler’s source graph. Plan approval remains a proposed extension.

```text
$ kamotsu --package libraries/iroha why sha2
…
21 paths from iroha
  iroha → sha2
  iroha → ed25519_dalek → sha2
  iroha → iroha_data_model → sha2
  iroha → norito → sha2
Showing 4 paths. Use --all-paths for the complete list.
```

| Proposed operation | Contract |
| --- | --- |
| `kamotsu plan --release` | Show the root, sources, edges, effective policy and its origin, proof profile, target recipe, and required steps. Report missing inputs and conflicts with manifest locations. Planning works without running a prover, compiler backend, generator, or network request. Unavailable tool identities are marked unresolved. |
| `kamotsu why <package>` | Explain the selected source and paths from the root. On a conflict show both chains, each declaring location, and the incompatible requirements. Keep the existing `kamotsu explain <obligation-id>` for individual proof goals. |
| `kamotsu why --rebuild <step>` | Read the last recorded execution. Show the changed named input, old and new digests, and the first affected step. Distinguish a changed input, an evicted witness, and a replay required on every build. |
| `kamotsu update <package> --preview` | With `--catalog FILE` or `--index FILE`, show old and new source identities, changed transitive edges, declared policies, capability grants, and affected roots. Label proof impact as pending until the compiler regenerates the goals. Applying the reviewed update requires the same starting lock and proposal digest. |

Use the existing `--message-format json` for CI and editor integrations. Keep display paths, timings, and cache-hit status outside the plan identity. A build can accept `--expect-plan <digest>` to require the fully resolved plan reviewed in CI. An incomplete plan is inspectable but cannot satisfy this check. If an input changes after review, report its name and digest before executing the changed plan.

## Resolution and lock behavior

**One graph per root.** Record a node for each selected package and a directed edge for each declaration. Each edge retains the declaring package, manifest field and source location, requested source or version, selected identity, and reason. Resolve a relative path from the declaring manifest. Snapshot source bytes once, then give the graph and those same bytes to the existing library checks and linker. Even a failed resolution should retain enough of the graph to explain a missing package, cycle, or conflicting source. [Package loader](../../crates/kamotsu/src/package.rs) · [Manifest format](../../crates/ofuda/src/manifest.rs)

Within a root, keep one source per package name and one owner per module. Today's language exposes transitive modules by ordinary names. Loading two versions of a library would require package-qualified module, goal, and certificate identities. A diamond that selects two different sources therefore reports the two paths. Separate roots may select different versions. If optional configurations are introduced later, make a named configuration an explicit input of the root. Capabilities continue to require their existing per-package grants and policy checks. [Source library and policy semantics](../../kotowari/05-toolchain.md)

**Keep exact sources as the first distribution format.** Import the existing `libraries/sources.toml` pins. Each Git pin carries an origin, full revision and tracked-file digest. The latter includes Git file modes and paths. Kamotsu separately computes its inventory of recognized source, manifests, policy and proofs over the linked closure. Record and check both identities. A README-only upstream edit can change the acquisition digest while leaving the linked source inventory identical. [Pin catalog](../../libraries/sources.toml) · [Checkout digest algorithm](../../libraries/checkout.py) · [Source inventory](../../crates/ofuda/src/inventory.rs)

A pinned root lives in a separate directory containing a canonical `Kamotsu.sources.lock` and an `objects/` directory. The lock selects the root, its exact Git origin, commit and tracked-file SHA-256, the corresponding pin for every dependency, and each original manifest edge. Initial `fetch` reads Git objects for the specified commits from checkouts beside the catalog. Staged or uncommitted changes in those checkouts have no effect. Network acquisition requires explicit `--online` and an HTTPS GitHub origin. Ordinary builds read and rehash the local objects.

`update NAME --catalog FILE --preview` reports the changed pins, semantic package sources, manifest edges, policies and capabilities for this root. It leaves the reviewed lock intact and can populate the object store. `--apply DIGEST` recomputes the proposal and compares the starting lock under a filesystem lock before replacing it. Existing pins outside the requested update stay fixed while still reachable. The proof impact is pending until the compiler regenerates goals.

The separate `Kamotsu.lock` records toolchain, linked dependency inventories, goals and proof selections. The control directory can hold a regenerated proof lock. A release checks the pinned source graph and `--locked` also compares the regenerated proof inputs with the selected proof lock. A producer flag, recognized proof lock and manifest are consulted in that order, with the native profile as the default for an unlocked package. [Proof lock contract](../../crates/ofuda/src/lock.rs) · [Profile selection](../../crates/kamotsu/src/proof_profile.rs)

A proposed follow-up for editable packages is `test --replace sha2=../makoto-sha2`. It would report the old and replacement identities and all affected declarations. The current update command accepts exact catalog pins.

Registry resolution uses a local index identified by a reviewed digest. A manifest binds each registry dependency to a name and a version requirement. Each package name has one Git origin in that registry. The resolver tries numerically higher versions first and backtracks when verified manifests impose incompatible constraints. It preserves unrelated existing pins during a targeted update and can reuse an already locked yanked release. The source lock stores the canonical index digest, selected versions, exact Git pins and original manifest requirements. A portable verifier rechecks the pinned manifests against the lock with the index and Git offline. [Registry format and commands](../../kotowari/05-toolchain.md#registry-version-ranges)

## Execution, reuse, and verification

A plan digest covers the schema version, logical root and operation, sorted source nodes and edges, effective policies, toolchain, proof profile, and recipe. A locked build also binds its expected lock inputs. A step that consumes generated C refers to the output of the C emission step. Once emission runs, the native build records the actual C digest alongside its target, fixed arguments, compiler, linker and SDK identities. This gives CI a stable plan to approve and a record of the bytes each step actually consumed. A source-only step needs no native SDK. Keep compact execution records under the root's build directory. Hash contents so touching a file leaves its identity intact and changing its contents with a preserved timestamp is visible. [Native recipe](../../crates/makoto-cgen/src/recipe.rs)

Start cross-worktree reuse with **proof search**, which can be expensive and yields independently checkable bytes. For `makoto-linear/3`, key a candidate witness by toolchain and producer version, profile, regenerated base, obligation ID, and goal digest. The base includes the linked definitions and every goal digest. Even a change to a sibling goal can invalidate the whole base. A cached witness saves search only after it replays against the verifier-selected goal. A corrupt cache entry is discarded and production may retry. A corrupt witness supplied to independent `verify` causes refusal. Any future rule for reusing witnesses across different bases needs a distinct proof profile and its own soundness tests. [Native base and certificate](../../crates/kamotsu/src/native_proof/mod.rs) · [Profile execution](../../crates/kamotsu/src/proof_profile.rs)

Concurrent writers stage immutable objects and install them atomically. Scope coordination to the object being produced, give readers of active builds a lease, and garbage-collect unreferenced objects under a size budget. An editor checking one root can proceed while another root publishes a release. A release still replays the complete linked program, checks each dependency's policy in its own scope, and performs the applicable artifact reproduction. An executable release builds twice in fresh directories. Independent verification checks the supplied evidence and reconstructs the artifact under its own policy. These steps must run even with a warm cache. Source replay and ARM64 machine-code qualification retain their respective claims. [Release](../../crates/kamotsu/src/release.rs) · [Independent verification](../../crates/kamotsu/src/verify.rs) · [Source soundness audit](../native-proof-soundness.md) · [ARM64 qualification](../arm64-qualification-inventory.md)

A pinned release writes a version 2 Ofuda with the canonical source lock digest and ships the full lock and tracked objects in `<name>.sources/`. Its verifier regenerates the graph from the bundled manifests, rehashes every tracked file and checks the linked inputs before proof replay and artifact reproduction. A verifier can supply an independently reviewed digest with `--expect-source-lock`. A local source lock, when present, must also match the certificate. Version 1 certificates for editable packages continue to use the local package sources. Registry snapshots are authenticated by a separately reviewed digest. Publisher signatures and a hosted registry would require additional trust and distribution mechanisms.

## Delivery and acceptance

| Order | First deliverable | Test that earns the next step |
| --- | --- | --- |
| 1 | Read-only `plan` and `why` over path libraries. Extract graph discovery from the current loader and use the same graph for `check` and `build`. | The Iroha fixture identifies the direct and transitive SHA-2 edges. The existing diamond keeps one library node and both incoming edges. Conflicts name both declarations. Planning leaves package locks untouched and works with Lean hidden. The seven acceptance fixtures retain their existing compiler and release behavior. [Source-library fixtures](../../crates/kamotsu/tests/source_libraries.rs) · [Acceptance corpus](../native-proof-tasks.md) |
| 2 | Per-root workspace scheduling, build explanations, and a local shared witness store. | Building a root alone or alongside a differently configured root gives it the same plan digest. A second disposable checkout of `transfer` at a different path and with different timestamps should need zero native searches and replay all 28 obligations on a warm release. A same-timestamp source mutation invalidates the affected inputs. A tampered bundled proof still fails verification. Measure cold and warm elapsed time, searches, replays and bytes retained before setting a speed target. |
| 3 | Exact-pin fetch, previewed updates and portable source bundles. | Export the pinned Norito, SHA-2 and SIMD UTF-8 sources into temporary siblings, relocate them, and reproduce the linked inventory offline. Swapping a mapped edge or altering a pinned input is detected. The catalogue pin now has recorded native coverage of 2,791 of 2,791 goals. Its separate public-example release policy still applies. [Recorded pin and reproduction procedure](../native-proof-tasks.md) |
| 4 | Registry ranges and a restricted source generator for the Vesta specialization in `iroha_pasta`. | A conflicting diamond explains both constraints. Reordering index entries yields the same solution. A previewed update applied to a changed lock refuses and reports the change. A generator has a pinned tool, declared input tree, fixed environment and output paths, and enforced access limits before its outputs can enter a release. |

### Iroha verification

On 4 December 2026, both `plan` and `plan --release` matched an independent walk of the local Iroha manifests. The initial comparison checked 25 package snapshots, 524 input files, and the requested path and manifest location of all 44 dependency declarations. `why sha2 --all-paths` returned all 17 independently enumerated routes. After `iroha_primitives` added a dependency on `norito` during verification, the same comparison found 45 declarations and all 21 routes across the same 25 packages. Both runs worked offline with Lean hidden and preserved every package lock.

On a frozen copy of the updated inputs, the old and new loaders passed the same 62 modules to the same compiler and produced byte-identical linked Core (8,966,480 bytes, `sha256:4775888b00ced86b0c06ad3d74b565bd962f6fa75007d23a295f7a9737a83dfc`). Their 526-file inventories, module order, interfaces, and policies and capability records for all 24 dependencies also matched. The earlier 61-module snapshot likewise produced identical Core. On both snapshots, `check` completed the front end and reported `U0006` for six external host operations whose compiler proof rules remain open.

### Transfer release in two checkouts

Two independent Git checkouts of `f9909a509106b9baca22e6a8379c9e8a44a84ebcb2e83c835b4add4b19f7c964` started with the same `examples/transfer` sources and separate, empty package targets. The second checkout's input timestamps were changed. Both ran the same immutable Kamotsu executable with Lean hidden and a fresh shared user cache. Each ran `build --release --native-proofs` to select native production over the fixture's committed Lean lock.

| Release | Proof searches | Witness replays | Cache hits | Witness bytes written | Witness bytes retained | Elapsed |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| First checkout | 28 | 28 | 0 | 8,953 | 8,953 | 55.1 s |
| Second checkout | 0 | 28 | 28 | 0 | 8,953 | 82.5 s |

The source plan digests matched. The lock, executable, Ofuda and all bundled evidence were byte-identical across checkouts. Both runs reproduced the executable in two fresh directories. The elapsed times cover the full releases on a host running concurrent tests. The warm release took longer overall in this measurement.

Independent verification accepted all 28 bundled witnesses and reproduced the executable. Editing a literal in `src/main.mkt` and restoring its timestamp changed the proof base. The next release ran 28 searches, and `why --rebuild native` named the file, both content digests and `check` as the first affected step. Corrupting a bundled witness caused verification to refuse the release with `O0804`, even with the shared cache populated.

Run `cargo test --locked --offline -p kamotsu --test shared_witnesses` on arm64 macOS with the configured Xcode tools to repeat the two-directory release, replay and corruption checks.

### Relocated Norito source bundle

The catalog selects Norito `cf2f34d6`, SHA-2 `b6d8dbc2` and SIMD UTF-8 `09845600`. Norito declares both dependency edges. After exporting the pinned graph and moving the bundle, an offline check with Git absent from the search path reported the following identities.

| Measured input or output | Value |
| --- | --- |
| Packages / declared edges / linked files | 3 / 2 / 396 |
| Canonical source lock | `sha256:1a28b67b2bd6b6ea98b034e4fa0ca9b9ff4cff2dd8b32c77df4dcece95cb059b` |
| Linked source tree | `sha256:72939f75202fbaece2d6c4f98a87645c2293f4db9bffef732dba587b80903ae2` |
| Compiler Core | `sha256:9b74d17f22cf815ef4d912950443ef13cfab59801a5d54631c1ea6fe902525a9` |

The regression independently compiles Git archives of the same commits through the editable-package loader. It compares the tree, linked file count and Core, then swaps the two edge mappings and checks that verification rejects the change. To reproduce it with the pinned Git objects available locally, run the following commands from the Makoto checkout.

```sh
cargo test --release --locked --offline -p kamotsu --test source_bundles -- --ignored --nocapture
cargo test --release --locked --offline -p kamotsu --test source_updates
```

The second command also releases a two-package fixture, runs its locked rebuild, moves the release away from its original sources and verifies its bundled proof. Changing a tracked README or supplying the wrong source lock causes refusal. [Native Norito coverage and release policy](../native-proof-tasks.md#current-norito-library-pin)

### Registry range qualification

The [Kamotsu package tests workflow](../../.github/workflows/kamotsu-package-tests.yml) runs the registry and generator regressions on changes to the compiler, catalog and workflow. It fetches the catalog-pinned `iroha_pasta` checkout so the Vesta reproduction and access checks run alongside the local Git fixtures.

The integration fixture publishes real local Git commits. Its root picks both `left` and `right`. The newest `left` wants `leaf ^2`, while `right` wants `leaf >=1.2, <2`. With `left 1.0.0` available, resolution backtracks to that release and selects `leaf 1.10.0` ahead of `1.2.0`. Reversing every package record and its field order yields the same reviewed index digest, identical source lock bytes and the same release plan digest in separate directories. The released fixture can be verified after removing its index and source checkouts.

With only `left 2.0.0` available, both index orders produce the same refusal. It names `left/Kamotsu.toml [dependencies.leaf]` on the route through `root@1.0.0 -> left@2.0.0` and `right/Kamotsu.toml [dependencies.leaf]` on the route through `root@1.0.0 -> right@1.0.0`, alongside the two requirements. The failed fetch leaves the source lock absent.

```sh
cargo test --locked --offline -p kamotsu --test source_updates registry_ranges::reordered_index_resolves_to_identical_locks_and_plans -- --exact
cargo test --locked --offline -p kamotsu --test source_updates registry_ranges::conflicting_diamond_explains_both_declaring_paths_and_ranges -- --exact
cargo test --locked --offline -p kamotsu --test source_updates registry_ranges::targeted_update_preserves_unrelated_versions_and_rejects_stale_review -- --exact
```

### Vesta generator qualification

The catalog-pinned `iroha_pasta` package ships the Wasm generator that derives the Vesta implementation and specification from Pallas. The regression runs `kamotsu generate --check` on a fresh checkout, regenerates both files and compares their bytes and compiler Core. Removing the second input or output permission makes the command fail and preserves both previous outputs. [Fresh checkout and regression commands](../../libraries/generators/iroha_pasta/README.md)
