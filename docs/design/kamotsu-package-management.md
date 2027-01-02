# Kamotsu package management and reproducible builds

**Design · 4 December 2026 · revision 3**

> The measurements and the `cargo test` commands below belong to the Rust
> implementation of December 2026, which is gone. The
> [retirement record](../rust-retirement.md) names the Makoto check that
> replaced each test. Most are in `toolchain/commands/tests` and
> `toolchain/package-tests`.

Kamotsu selects sources, builds and proves a package, and publishes a release that anyone can verify. Revision 1 of this document proposed five changes drawn from Cargo's best-known problems, and milestones 1 to 4 delivered them. Revision 2 widened the comparison to the whole of Cargo's documented problem list, recorded three defects in the delivered code, and set out milestones 5 to 11 from two independently written positions. An adversarial review of that text then found eleven rules that a tool could satisfy while defeating their purpose. This revision replaces those rules, corrects the status claims the code did not support, and records what milestones 5 and 6 delivered. [Round 1 positions](2026-12-04-kamotsu-round1-positions.md) · [Round 2 review and closure](2026-12-04-kamotsu-round2-review.md) · [Toolchain reference](../../kotowari/05-toolchain.md)

A successful compilation proves the program Kamotsu selected. It says nothing about whether the developer tested the checkout they meant to test, whether CI built the plan a reviewer approved, or whether the release a user installs is the one that was verified. The design makes each of those three independently checkable.

## Rules

Each rule is written so that a test can fail it. The status column says where the rule stands today.

| # | Rule | Status |
| --- | --- | --- |
| R1 | **One graph.** `plan`, `why`, the compiler and the verifier build the dependency graph with the same code, and one invocation reads each source once. Two invocations share nothing, which is why approving a plan is a separate rule (R11). | Delivered, milestone 1 |
| R2 | **A root is its own universe.** What a root selects, grants and proves depends on its manifests and locks. It is unaffected by other workspace members, the working directory, the environment and user-level configuration. | Delivered, milestones 2 and 5 |
| R3 | **Nothing ambient.** Every process Kamotsu starts has a stated list of inputs. The environment, working directory, home directory, locale, time zone and umask can change where data is stored, how many jobs run and how output is displayed. None can change a plan digest, an executable byte or a verdict. | Inventory and hostile-environment test delivered, milestone 5. Host libraries of checked builds bound by content and published modes fixed, 5 December. The headers of the host runtime are bound, the checked host link reads no compiler runtime archive and a checked executable loads no OpenSSL configuration file, 5 December (D-159 to D-162). The trust store of `os_tls_verified` is a stated run-time input of the program, outside every digest |
| R4 | **No package code runs to discover a graph.** Manifests are data, and planning executes nothing a package supplies. Compilation replays each pinned WebAssembly generator with declared inputs and outputs, and every verifier replays it again. | Delivered, milestone 4 |
| R5 | **Sources are identified by content.** A dependency is a Git commit with a tracked-file digest, and every object is checked against its pin whoever served it. Network access needs `--online`. | Delivered, milestone 3, bound to the recorded origin. Mirror selection in milestone 10 |
| R6 | **One source per package name in a root, one owner per module.** A conflict names both declarations and both routes. Kamotsu never links two versions of one package. | Delivered, milestones 1 and 4. A conflict between two registries lists every request for the package, milestone 7 |
| R7 | **A declaration without a range selects nothing.** In a registry resolution a path-only dependency needs a version that someone reviewed: a pin the lock already holds, a range in the root manifest, or an exact `--pin` on the command. Anything else is refused, however many candidates exist. | Delivered, milestone 6 |
| R8 | **Resolution is decided by authenticated facts.** An authenticated release that cannot be used is bypassed and reported, on success as well as on failure. A release that cannot be read leaves the resolution undecided, and one that fails authentication aborts it. Neither is a reason to select an older release. | Delivered, milestone 6 |
| R9 | **History does not change under a lock.** A newer snapshot keeps every record of the reviewed one at the same commit, digest and origin. Yanks and advisories are the only permitted changes. | Delivered, milestone 6: locked records always, the whole previous snapshot when it is supplied. Signed checkpoints in milestone 10 |
| R10 | **A local replacement is total or refused.** `--replace NAME=PATH` rebuilds the graph from the root through the replacement's own manifest and takes over every edge to that package, or stops before compiling. A replaced plan writes no lock and cannot be released. | Delivered, milestone 5 |
| R11 | **The approved plan is the plan that runs.** `--expect-plan` compares one approval digest that binds the source plan and the measured identity of every external tool the command may run. A difference is refused before any proof search, generator run or compilation. | Delivered, milestone 5. Since 5 December an approved proof run inventories the Lean kernel again before it writes a lock, builds or publishes |
| R12 | **A generation's name certifies its bytes.** Publication reuses an identical generation, refuses a divergent one and never rewrites one. `target/release` moves by one atomic switch, and the previous generation stays for its readers. | Delivered, milestone 6. Reader leases in milestone 9 |
| R13 | **Caches cannot change a verdict.** A cached witness saves search only after it replays. Verification reads the supplied bundle. Collection respects leases. Two valid witnesses for one goal still give different evidence bytes, so byte-identical evidence also needs deterministic selection. | Verdicts delivered, milestone 2. Deterministic selection, sources and generations in milestone 9 |
| R14 | **A package refers only to what it declares.** Every resolved reference to a module, imported or written with a qualified name, must be owned by the package or by a dependency it declares. A private dependency's types cannot appear in a public declaration. | Delivered for packages that opt in, milestone 7. Stored proof scripts are not examined. Publication will require the opt-in |
| R15 | **Versions are claims the tool checks.** `compat` decides from the complete public surface whether a new version can replace an old one, and answers `unknown` when it cannot decide. `test --bounds` proves each declared floor. | Delivered, milestone 8. A consuming root can require certified updates. No selection requires them by default |
| R16 | **Configurations are packages.** A variant is a separately named root with its own manifest, grants, lock and Ofuda. No declaration can switch code on or off in another package. | Adopted. Needs no mechanism |
| R17 | **Updates are reviewed diffs.** A preview shows source, edge, policy, capability and advisory changes, bypassed candidates and downgrades. Applying needs the proposal digest and the unchanged starting lock. | Preview and apply delivered, milestone 3. A first `fetch` has no preview and checks the supplied index digest. Advisories, bypasses and downgrades delivered, milestone 6. Several named packages in one proposal, and reconciliation of an editable root, delivered, milestone 7. Signed reviews in milestone 10 |
| R18 | **Publication is one reviewed change to a checkpoint, and installation never resolves.** A workspace publishes its eligible packages together or none of them. `tool install` verifies and installs the bytes the checkpoint binds. | Milestones 10 and 11 |

## What to learn from Cargo

Severity is for Makoto. **Critical** means the problem can cross a trust or artifact-identity boundary. **High** means it can change the program, a contract or a reproducibility claim. **Medium** costs development time.

### Selecting sources

| Cargo problem | Severity | Kamotsu |
| --- | --- | --- |
| Building two workspace members together gives a shared dependency the union of the features each requested separately. The issue has been open since 2017 and the per-package mode is nightly only. [Issue #4463](https://github.com/rust-lang/cargo/issues/4463) · [Feature unification tracking](https://github.com/rust-lang/cargo/issues/14774) | High | R2. Each root is planned alone and a workspace schedules the plans. Delivered. |
| Features are additive switches. Mutually exclusive back ends are awkward, and *n* features give 2ⁿ combinations of which Cargo tests one. [Cargo features](https://doc.rust-lang.org/cargo/reference/features.html) · [Issue #2980](https://github.com/rust-lang/cargo/issues/2980) | High | R16. A proof-first language cannot publish a configuration nobody proved. A variant is a package, so the set of configurations is the set of roots the publisher released. |
| Two incompatible versions of one crate can be linked together with distinct type identities. [Version-incompatibility hazards](https://doc.rust-lang.org/cargo/reference/resolver.html#version-incompatibility-hazards) | High | R6. Delivered. Separate roots may differ. |
| A library's committed lock is ignored by its consumers, so its CI can pass on a closure nobody else gets. [Cargo FAQ](https://doc.rust-lang.org/stable/cargo/faq.html#why-have-cargolock-in-version-control) | High | Each consumer pins and proves its own linked closure. R15 adds evidence for the range the author advertised. |
| Normal resolution prefers the newest eligible version, so a declared minimum can go untested for years. Testing minimums needs a nightly flag. [Issue #5657](https://github.com/rust-lang/cargo/issues/5657) · [Direct minimal versions](https://doc.rust-lang.org/cargo/reference/unstable.html#direct-minimal-versions) | High | R15, `test --bounds`. Go builds the declared minimums by construction. Kamotsu keeps newest-first selection and proves both ends of the range. Milestone 8. |
| The compiler version is outside the lock. `rust-version` is a minimum, and the toolchain file belongs to rustup and is found by walking up from the working directory. [Rust-version resolution](https://doc.rust-lang.org/cargo/reference/resolver.html#rust-version) · [rustup overrides](https://rust-lang.github.io/rustup/overrides.html) | High | The manifest names an exact Makoto version and the proof lock binds the toolchain build. Delivered. R11 adds the native tools. |
| A `[patch]` can be left unused by a version mismatch or an existing lock, and Cargo's own walkthrough tells the developer to check. One report describes `cargo update` leaving an unused path patch without a warning. [Overriding dependencies](https://doc.rust-lang.org/cargo/reference/overriding-dependencies.html#testing-a-bugfix) · [Issue #12464](https://github.com/rust-lang/cargo/issues/12464) | High | R10. Milestone 5. |
| `cargo update` with no argument re-resolves the whole graph. `cargo update SPEC` targets one package and `--precise` chooses its version, and reproducing a historical resolution is an open request. Lock merge conflicts are common enough for the FAQ to mention. [Issue #5221](https://github.com/rust-lang/cargo/issues/5221) · [Cargo FAQ](https://doc.rust-lang.org/cargo/faq.html) | Medium | `update NAME` holds every unrelated pin, and nothing changes without a preview and its digest. Several names move together in one proposal when none can move alone. Both locks have one canonical byte form. `--locked` rejects a stale proof lock, and an unlocked release rewrites it. Delivered, milestones 3, 4 and 7. |
| Resolver errors can blame the wrong requirement. [Issue #16393](https://github.com/rust-lang/cargo/issues/16393) | Medium | A conflict prints both manifest fields, ranges and routes. Delivered. R8 adds the rejected candidates and their reasons. |
| A type from an implementation dependency can leak into a public API, and the lint that would catch it is unstable. [Public dependencies](https://doc.rust-lang.org/cargo/reference/unstable.html#public-dependency) | High | R14. A package that opts in may name only what it declares, and a dependency's item in its public surface needs a public edge. Delivered, milestone 7. A package that has not opted in still sees every transitive module by its plain name, and publication will require the opt-in. |

### Building and reusing work

| Cargo problem | Severity | Kamotsu |
| --- | --- | --- |
| A build script or procedural macro is host code with the developer's privileges. Typosquats uploaded build scripts that attempted exfiltration in 2023, and a compromised `arrayref` release used one to fetch a payload in August 2026. [Issue #5720](https://github.com/rust-lang/cargo/issues/5720) · [2023 postmortem](https://blog.rust-lang.org/inside-rust/2023/09/01/crates-io-malware-postmortem/) · [arrayref incident](https://blog.rust-lang.org/2026/08/20/supply-chain-attack-on-arrayref/) · [Sandboxing goal](https://goals.rust-lang.org/2024h2/sandboxed-build-script.html) | Critical | R4. Delivered. SwiftPM sandboxes its plug-ins the same way. Procedural macros and native library discovery stay out of scope until the compiler has a proof model for them. |
| Freshness depends on timestamps and on what a build script chose to report. Content checksums are nightly only. Diagnosing a rebuild means enabling logging beforehand, and the request for an explanation has been open since 2016. [Change detection](https://doc.rust-lang.org/cargo/reference/build-scripts.html#change-detection) · [Issue #2904](https://github.com/rust-lang/cargo/issues/2904) · [Checksum freshness](https://github.com/rust-lang/cargo/issues/14136) | High | Content digests and a record of the latest attempt for each root. `why --rebuild` explains that run after the fact. Delivered. |
| `cargo tree` approximates the graph a build uses. [Cargo tree](https://doc.rust-lang.org/cargo/commands/cargo-tree.html#feature-unification) | Medium | R1. Delivered. |
| Every worktree rebuilds and stores the same intermediates, and `target/` grows without collection. [Cross-workspace cache goal](https://goals.rust-lang.org/2026/cargo-cross-workspace-cache.html) · [Target directory size goal](https://goals.rust-lang.org/2026/target-dir-size.html) | Medium | R13. Proof witnesses are shared with a byte budget. Source objects are still per control directory. Milestone 9. |
| An editor check waits behind another command that holds the build-directory lock. [Issue #4282](https://github.com/rust-lang/cargo/issues/4282) · [Target-dir locking](https://blog.rust-lang.org/inside-rust/2026/01/07/this-development-cycle-in-cargo-1.93/#target-dir-locking) | Medium | Witnesses use per-key leases. Release generations get reader leases in milestone 9. |
| The directory Cargo is started from selects which `.cargo/config.toml` files apply, and environment variables can swap the compiler wrapper and flags. [Configuration](https://doc.rust-lang.org/cargo/reference/config.html#hierarchical-structure) | Critical | R3. Native commands already run with a cleared, fixed environment. Milestone 5 states the list and tests a hostile environment. |
| `cargo vendor` gives sources and a configuration snippet. It cannot reproduce an executable by itself. [Cargo vendor](https://doc.rust-lang.org/cargo/commands/cargo-vendor.html) | High | A pinned release ships its sources, and a verifier rehashes them offline and rebuilds the artifact. Delivered. |
| Absolute paths, including the home directory, end up in binaries and debug information. [RFC 3127](https://rust-lang.github.io/rfcs/3127-trim-paths.html) | High | A release builds twice in fresh directories and compares the bytes, and a second checkout at another path produced an identical executable, Ofuda and evidence. Delivered, milestone 2. |

### Registry and supply chain

| Cargo problem | Severity | Kamotsu |
| --- | --- | --- |
| A `.crate` archive has a rewritten manifest and best-effort repository metadata. Reviewing the repository does not establish what the archive contains. [Package format](https://doc.rust-lang.org/cargo/commands/cargo-package.html#cargo_vcs_infojson-format) | Critical | R5. The source is the commit. Delivered. |
| Names are flat. A prefix confers no ownership and misspellings keep selecting malware. [Namespaces RFC](https://rust-lang.github.io/rfcs/3243-packages-as-optional-namespaces.html) · [rustdecimal, 2022](https://blog.rust-lang.org/2022/05/10/malicious-crate-rustdecimal/) · [faster_log, 2025](https://blog.rust-lang.org/2025/09/24/crates.io-malicious-crates-fasterlog-and-asyncprintln) | Critical | A dependency names its registry and a name has one origin in a snapshot. R9 stops the origin from moving. Owner scopes and reserved look-alike spellings come with the signed registry in milestone 10. |
| A consumer has no publisher signature over what it downloads. Archive bytes can be checked against a trusted checksum, but a mirror's freshness and the publisher's identity need separate authentication. [Trusted publishing RFC](https://rust-lang.github.io/rfcs/3691-trusted-publishing-cratesio.html) · [Mirroring goal](https://goals.rust-lang.org/2026/mirroring.html) | Critical | Today a reviewer authenticates a snapshot by its digest, and every object is checked against its pin whoever served it. Publisher keys and signed snapshots are milestone 10. |
| A release from a taken-over account reaches every fresh resolution at once. The malicious `arrayref` versions were live for under two hours. Cargo added a publish-age cooldown in 1.100. [arrayref incident](https://blog.rust-lang.org/2026/08/20/supply-chain-attack-on-arrayref/) · [Cooldown](https://github.com/rust-lang/cargo/pull/17335) | Critical | A root never follows a live index. A new release reaches it through a snapshot whose digest someone reviewed. An update is previewed and applied by digest, and a first `fetch` checks the index digest the operator supplies. Delivered, milestone 4. |
| A version's bytes are fixed only by the registry's good behaviour. A forum report describes a deleted version republished with other contents. [Report](https://internals.rust-lang.org/t/published-crate-versions-are-not-immutable-and-have-changed/22917) | Critical | R9. Go's checksum database is the model: a version's bytes never change. Milestone 6 checks it between two snapshots, and signed numbered snapshots in milestone 10 make it a property of the registry. |
| A locked vulnerable version keeps building after a yank, and advisories live in separate tools. [Cargo yank](https://doc.rust-lang.org/cargo/commands/cargo-yank.html) · [RustSec](https://rustsec.org/) | High | Locked yanks stay reproducible. `audit --index` reports locked releases that a snapshot yanks or advises against. Milestone 6. |
| Who reviewed a dependency change is recorded outside Cargo, if at all. [cargo-vet](https://mozilla.github.io/cargo-vet/) | High | R17. The preview already prints policy and capability changes. Signed reviews are milestone 10. |
| Any dependency can read files or open sockets, and the tools that restrict it are third-party and partial. [cackle](https://github.com/cackle-rs/cackle) | Critical | Capabilities are denied unless a package's manifest grants them, and a policy sets the ceiling for the linked program. Delivered before this design. |

### Versions, publication and installation

| Cargo problem | Severity | Kamotsu |
| --- | --- | --- |
| Compatibility is the maintainer's judgment. A study of the top 1,000 crates found that 17% had shipped at least one release that broke the promise. [SemVer guidance](https://doc.rust-lang.org/cargo/reference/semver.html) · [Study](https://predr.ag/blog/semver-violations-are-common-better-tooling-is-the-answer/) | High | R15. Elm derives the bump from a type diff and cannot see a change in behaviour. Makoto has public contracts the compiler understands, so it can. Milestone 8. |
| Publishing a workspace can leave part of it public after a server failure. [Cargo 1.90 notes](https://doc.rust-lang.org/stable/cargo/CHANGELOG.html#cargo-190-2025-09-18) | High | R18. Milestone 10. |
| Until Cargo 1.100, `cargo install` ignored the packaged lock unless `--locked` was given. It still compiles from source, and prebuilt binaries come from a third-party tool with optional signatures. [Issue #7169](https://github.com/rust-lang/cargo/issues/7169) · [cargo-binstall](https://github.com/cargo-bins/cargo-binstall) | High | R18. Milestone 11. |

### What other package managers got right

| Lesson | Where Kamotsu uses it |
| --- | --- |
| Go's checksum database fixes the bytes of every version, so an untrusted proxy cannot substitute content. [Go modules reference](https://go.dev/ref/mod) | R5 and R9 |
| Go selects the highest minimum that any module in the graph requires, so lower bounds are exercised when nothing asks for more. One author's floor can still go untested. [Go modules reference](https://go.dev/ref/mod) | R15, `test --bounds` |
| Elm diffs the public API and dictates the version bump. | R15, `compat`, extended from types to contracts |
| pnpm keeps one content-addressed store and lets a package see only the dependencies it declares. [pnpm motivation](https://pnpm.io/motivation) | R13 and R14 |
| Bazel and Nix key every action by the content of declared inputs. [Bazel hermeticity](https://bazel.build/basics/hermeticity) | R3 and R11 |
| SwiftPM runs build plug-ins in a sandbox with declared outputs and no network. [SE-0303](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0303-swiftpm-extensible-build-tools.md) | R4 |
| Deno grants a program no access without an explicit permission. [Deno security](https://docs.deno.com/runtime/fundamentals/security/) | Capability grants and the policy ceiling |
| Cargo lets a dependency name its registry, which fixes where it is looked up. An omitted registry selects the default. [Cargo registries](https://doc.rust-lang.org/cargo/reference/registries.html) | Kept and made mandatory. A registry edge always names its registry |

## Defects the review found in milestones 1 to 4

| Defect | Evidence | Fix |
| --- | --- | --- |
| A successful release can leave stale or damaged bytes published. When `target/releases/<Ofuda digest>` already exists, publication checks only the source sidecar and discards the staged release. Independent verification still catches the difference. | `crates/kamotsu/src/release.rs`, `publish_release` | Fixed in milestone 6 (R12). The whole generation is compared and a divergent one is refused. |
| Registry resolution turns a path-only dependency into the requirement `*`. A fresh solve can give Norito a new SHA-2 major although Norito's manifest names no version at all. | `crates/kamotsu/src/sources/registry.rs`, `add(dep, "*", …)` | Fixed in milestone 6 (R7). |
| The digest that `plan --release` prints leaves the compiler, linker, SDK and inspector unresolved. Two machines with different native tools print the same digest, so it cannot be what CI approves for a native build. | `crates/kamotsu/src/package/plan.rs`, `PlanInputs::digest` · `crates/kamotsu/src/commands/plan.rs`, `"status": "unresolved"` | Fixed in milestone 5 (R11). The approval digest binds the measured recipe and the Lean kernel. |

Two gaps are usability rather than soundness. An editable binary cannot depend on a registry library, because the editable loader rejects registry edges and the first `fetch` refuses a directory that holds a `Kamotsu.toml`. And the solver commits to versions before it builds the checked graph, so a newest release that needs another toolchain fails the resolution although an older release would work. Milestones 7 and 6 fix them.

## What the developer sees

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

| Operation | Contract | Milestone |
| --- | --- | --- |
| `kamotsu plan [--release]` | Show the root, sources, edges, effective policy and its origin, proof profile, target recipe and required steps. Report missing inputs and conflicts with manifest locations. Planning runs no prover, compiler back end, generator or network request. | 1 |
| `kamotsu why <package>` | Explain the selected source and every path from the root. On a conflict show both chains, each declaring location and the incompatible requirements. | 1 |
| `kamotsu why --rebuild <step>` | Read the last recorded attempt. Show the changed named input, both digests and the first affected step. | 2 |
| `kamotsu update <package> --preview`, `--apply DIGEST` | Show old and new source identities, changed edges, policies and capability grants. Applying needs the same starting lock and the reviewed proposal digest. | 3 |
| `kamotsu fetch --index FILE`, `registry digest FILE` | Resolve version ranges against a reviewed snapshot and pin the result. | 4 |
| `kamotsu generate [--check]` | Rerun the pinned generator and compare its outputs with the package sources. | 4 |
| `--replace NAME=PATH` on `plan`, `why`, `check`, `build`, `test`, `run` | Use the checkout at `PATH` for every edge to `NAME` in this root, and print the old and new digests and each affected declaration. Several replacements apply together. Refuse when the name differs, when the final graph does not reach the replacement, when an edge cannot accept it, and with `--workspace`. | 5 |
| `--expect-plan DIGEST [--plan-file FILE]`, `plan --resolve-tools`, `plan --emit FILE [--for CLASS]` | `plan` prints the approval digest for each class of command. The command recomputes its plan and refuses before proving when the digest differs. An emitted plan file is a diagnostic aid that must itself hash to the expected digest. With it the refusal names the first changed input. | 5 |
| `kamotsu registry diff OLD NEW` | Check that the newer snapshot extends the older one and list additions, yanks and advisories. | 6 |
| `kamotsu audit --index FILE` | Report locked releases that the snapshot yanks or advises against. | 6 |
| `--pin NAME=VERSION` and `--previous-index OLD` on `fetch` and `update` | Bind a path-only dependency to an exact reviewed version. Check every record of the previous snapshot for rewritten history. | 6 |
| `kamotsu fetch --index FILE --expect-index DIGEST` beside an editable `Kamotsu.toml` | Pin the registry dependencies of a package under development in a format 3 source lock. The root and its path dependencies stay editable. | 7 |
| `kamotsu update [NAME…] --index FILE --preview`, `--apply DIGEST` | Move several named packages in one proposal. In an editable root, also reconcile the lock with the requests its editable manifests declare now. No name is needed for that. | 7 |
| `strict_dependencies = true`, `visibility = "public"`, `kamotsu check --strict-dependencies` | Hold a package to the dependencies it declares and to its public edges. Measure both rules over a whole graph without opting in. | 7 |
| `kamotsu build --release` and `kamotsu verify` in an editable root | Write a version 3 Ofuda that binds the source lock, and verify it in place. | 7 |
| `kamotsu compat --from OLD --to NEW [--subject NAME]`, `compat … --replay record.json` | Decide whether a new version can replace an old one, and write a certificate that replays without search. | 8 |
| `kamotsu test --bounds --index FILE` | Check and test the root at the floor of each range it declares, and at all floors together. Keep every lock that was tested. | 8 |
| `kamotsu update … --preview [--cert-dir DIR]`, `[updates] require_certified = true` | Label each changed package certified compatible, certified incompatible or unchecked. Refuse to apply an update that is not certified compatible throughout. | 8 |
| `kamotsu cache status`, `cache gc --budget BYTES [--dry-run]` | Report and collect the shared stores without touching a leased object. | 9 |
| `kamotsu review sign`, `publish --workspace --prepare`, `publish --apply DIGEST` | Endorse an update. Stage and expose a set of packages in one step. | 10 |
| `kamotsu tool install SCOPE/NAME@VERSION` | Verify a published release under the installer's policy and switch a versioned launcher. | 11 |

Use `--message-format json` for CI and editors. Display paths, timings and cache-hit status stay outside every plan identity.

## Resolution and lock behavior

**One graph per root.** Record a node for each selected package and a directed edge for each declaration. Each edge keeps the declaring package, manifest field and source location, the requested source or version, the selected identity and the reason. Resolve a relative path from the declaring manifest. Snapshot source bytes once, then give the graph and those bytes to the library checks and the linker. A failed resolution keeps enough of the graph to explain a missing package, a cycle or a conflicting source. Package loader (`crates/kamotsu/src/package.rs`) · Manifest format (`crates/ofuda/src/manifest.rs`)

**One source per name.** Makoto exposes modules by plain names, so loading two versions of a library would need package-qualified module, goal and certificate identities throughout the language. A diamond that selects two sources reports both paths. Separate roots may select different versions.

**Exact sources first.** Each Git pin carries an origin, a full revision and a tracked-file digest that includes file modes and paths. Kamotsu separately computes its inventory of recognized sources, manifests, policy and proofs over the linked closure, and records both. A pinned root lives in a control directory with a canonical `Kamotsu.sources.lock` and an `objects/` directory. Ordinary builds read and rehash local objects with Git absent. [Pin catalog](../../libraries/sources.toml) · Source inventory (`crates/ofuda/src/inventory.rs`)

**Registry ranges.** A manifest binds a registry dependency to a registry name and a version requirement. The resolver tries higher versions first and backtracks. A targeted update holds unrelated pins. A yanked release that is already locked stays reproducible. The source lock stores the index digest, the selected versions, the Git pins and the original requirements, and a portable verifier rechecks them offline. [Registry format](../../kotowari/05-toolchain.md#registry-version-ranges)

**Unranged edges (R7).** A path-only declaration states no version, so it cannot select one. Inside a registry resolution the dependency it names must be bound to a version someone reviewed: the pin the lock already holds, a range that the root manifest declares for that package, or `--pin NAME=VERSION` on the `fetch` or `update` that creates the selection. A range from another package does not speak for the path-only declarer. The number of candidates does not either: when the release an author developed against is yanked, the only eligible release left can be a new major. An unbound edge refuses the whole resolution and names every path-only declaration, the eligible versions and both remedies. The solver never picks an older version of the declaring package to avoid the question, and a pin that the final selection does not use is refused. Publication will reject path-only edges outright, which ends the case for packages published under these rules.

**Admissible candidates (R8).** The solver authenticates a candidate's index record, commit and tracked tree before it reads the manifest, and keeps three outcomes apart. A candidate that is authenticated and unusable is bypassed and the next one is tried. It is unusable when it names another toolchain version, when it owns a module that a selected package already owns, or when it is a binary where a library is needed. A candidate whose objects are not available leaves the resolution undecided. The command stops and says what to acquire, because otherwise a machine with a partial cache would lock an older release than a machine with a full one. A candidate whose bytes fail their digest aborts the resolution, because an older release is no answer to a corrupted or substituted one. Every bypass is printed and recorded on success as well as failure. An update that would move a package below its locked version is labelled a downgrade in the proposal the reviewer approves.

**Continuity (R9).** `registry diff OLD NEW` accepts additions, yanks and advisories and rejects a changed commit, a changed digest, a removed record or a moved origin. A source lock holds the digest of the snapshot it was resolved against and the records it selected. `update` and `fetch` therefore always check the locked records. With `--previous-index OLD`, where `OLD` must hash to the digest in the lock, they check every record, including the newer version an update is about to select. Each command states which of the two it checked. That is all two snapshots can establish. An unchanged origin URL shows that the spelling did not move, and says nothing about the owner. A first `fetch` has nothing to compare with except the index digest the operator supplies. Signed, numbered checkpoints with consistency proofs make continuity a property of the registry in milestone 10.

**Local replacement (R10).** `--replace sha2=../sha2-fix` snapshots the replacement once. All replacements on a command apply together. Kamotsu rebuilds the graph from the root, takes a replaced package's edges from the replacement's manifest and drops whatever is no longer reachable. Then it checks the result. The replacement must declare the same package name, be a library for the same toolchain, satisfy every incoming range, keep module ownership unique, create no cycle and be reachable. A replacement that the final graph does not use is refused. In a pinned root every surviving dependency must be another replacement or a pin the lock already holds that satisfies the declared requirement, so a replacement that needs a newer major than the lock holds is refused with the edge named. Nothing is acquired or resolved. The digest of a replaced plan binds each replacement's name, the identity it displaced and its own identity, so it differs from the unreplaced plan even when the bytes are equal. A replaced plan writes neither lock and is refused by `--release`, `prove`, `fetch`, `update`, `bundle` and `--workspace`. Promotion to a real dependency goes through a pin and a reviewed update. A path dependency that a replacement declares in a pinned root is held to the rule of every pinned graph: it must select the catalog sibling of the declared name, as `foo = { path = "../foo" }` does. A declaration such as `foo = { path = "../bar" }` used to select the pinned `foo` by name. It is now refused with the manifest, the field and the written path named.

**Joint updates (R17).** `update A B --preview` releases exactly the named pins and holds every other one. The set is fixed before the search, so a candidate's manifest, the search order and `--pin` cannot enlarge it. A target that cannot move reports each newer release that was not taken and why. A release is bypassed when its own branch fails only for the authenticated reasons of R8, and excluded when a requirement or a held pin stands in the way, with the declaration named. Two packages that each fail alone, because each newer release needs the other's, move together when both are named. The proposal lists the targets with their outcomes and the names it introduces and drops, and its digest covers all of it.

**Editable roots with registry dependencies.** `fetch --index FILE --expect-index DIGEST` beside an editable manifest writes a format 3 source lock. It names the editable packages, which are the root and what it reaches through path declarations. It pins every registry package the closure selects and records every package's source requests. Editable packages are read in place. Pins are read from the object store and rehashed. Every loading command regenerates the graph from the manifests it captured and requires it to equal the lock. An edited function therefore changes the plan, and an edited dependency request stops the command and names `kamotsu update --index FILE --preview`. One resolver serves the fetch and the update. It is seeded with the editable packages as fixed facts, so a registry release that claims a module of an editable package is bypassed and not selected. Strictness and visibility are manifest policy and never enter a lock.

**Reconciling an editable root.** The update takes its starting side from the lock and its authenticated objects alone, because the loader refuses exactly the drift the update exists to repair, and because an editable directory the lock names may have moved. The proposed side is the editable closure on disk. The update may move the named packages and the pins that a request of an editable package no longer admits, and nothing else. A release that would need another held pin to move refuses the update and names that pin, so that the operator names it. The proposal lists each forced release with the declaration that caused it, every changed request with its manifest location, and each name that changed between editable and registry-selected. An update stays in the lock's registry. Removing the last registry request leaves a valid lock with no pins. Applying acquires nothing: the preview read every object the same inputs need, so a manifest edited after the preview leaves the lock and the store as they were.

**Releases of an editable root.** A release there is a version 3 Ofuda. It has the fields of version 2 and binds the digest of the format 3 lock. It ships no sidecar, because the root and its path dependencies are directories and not Git objects. The certificate's version is its source mode, and only the loaded lock decides it. `verify` checks a version 3 certificate in place. Before it compiles anything, it requires a format 3 lock with the bound digest in the directory, and agreement with `--expect-source-lock` when that is given. A version 1 certificate is refused beside any source lock, and a version 2 certificate beside another lock. Without the lock digest, a second checkout that selects the same version at another commit, differing only in a file the compiler does not read, would verify the first checkout's certificate. A version 3 certificate does not say where the root and its path dependencies came from, and it is not portable. Publication freezes the root into an exact source object in milestone 10.

## Execution, reuse and verification

**Plan approval (R11).** The source plan digest covers the schema version, the logical root and operation, the sorted source nodes and edges, the effective policies, the toolchain build, the proof profile and the recipe name. A locked build also binds its lock inputs. It is the same on every host. It is not enough to approve a command, because commands run external tools that the source plan does not name. `test --native` compiles harnesses with the host compiler even on a library. `check`, `run` and `test` run Lean when the profile in effect is `saniwa/0.1`. So `--expect-plan` compares an approval digest: the digest of a record that holds the source plan digest and, for each external tool, either its measured identity or an explicit statement that this command never runs it. The native entry is the measured recipe: compiler, linker, SDK inputs, inspector, fixed environment and arguments. The kernel entry is the Lean installation the replay would use. A tool that the command needs and cannot measure makes the plan unapprovable. `plan` prints the approval digest for each class of command. The expected digest belongs in CI configuration that the change under review cannot edit. The command recomputes the plan from the snapshots it is about to compile and compares. A plan file written by `plan --emit` only helps the refusal name the first changed input, and it is used only when it hashes to the expected digest, so yesterday's file cannot approve today's sources. The generated C receives its actual digest when emission runs, and the execution record keeps the bytes each step consumed. Measuring costs time, about 2 seconds for the native recipe and about 8 for the Lean kernel on a debug toolchain, so `plan` measures only with `--resolve-tools` or when `--emit` or `--expect-plan` needs an identity, and otherwise names what each class still needs. An executing command always measures what its class requires. The native recipe is measured once for the process, so the command builds with the tools it approved. The Lean installation is inventoried once for the process as well, and only the pinned distribution is accepted, so the gate and the proof run hold one value and comparing their two records could never fail. A file added under the installation after the gate passed would be executed and the Ofuda would still record the pinned digest. So a command that passed `--expect-plan` and ran Lean takes a fresh inventory of the directory it executed, after its last use of Lean, and refuses with `K0007` unless that inventory and the run's own record equal the approved kernel. The check comes before the lock is written, before the native build and before publication. The run issues no receipt for its replay base, and a refusal withdraws one held for a base with the same contents. One window remains: a change that is undone before the second inventory is not detected.

**Nothing ambient (R3).** Inputs are stated per process. Kamotsu itself reads `KAMOTSU_JOBS`, `KAMOTSU_EVIDENCE_CACHE`, `KAMOTSU_WITNESS_CACHE_BYTES`, `XDG_CACHE_HOME` and `HOME`, and `plan` prints their effective values and origins outside the digest. The first inventory missed five more inputs: `ELAN_HOME`, the two Saniwa timers `SANIWA_PRODUCER_SECONDS` and `SANIWA_TEST_WATCHDOG_MS`, `MAKOTO_BLST_PREFIX`, and Git found through `PATH`. The toolchain reference now lists every input with what it can change. Most can change availability only. `ELAN_HOME` selects a Lean installation that is authenticated against the pinned distribution and whose identity is in the approval digest. The timers can turn an obligation inconclusive and cannot change accepted evidence. Git output is rehashed against the pin. Native tools run from fixed paths with a cleared environment. `MAKOTO_BLST_PREFIX`, with its fallback search of Homebrew and `/usr/local`, and a fixed OpenSSL path supply host libraries to checked builds of programs that use the BLS, TLS or cryptographic host operations. These were outside every digest. The approval digest of the checked classes, `build` and `test --native`, now binds each library by content: a digest of the headers a build may read and the digest of each static archive it links. The directory that supplied them is displayed and is not part of the identity, because the build links verified copies in its private stage and the same bytes under two prefixes are one approval. The need is read from the identifier tokens of the module sources, since approval precedes the front end, so it can name a library the program does not link and cannot miss one. A library that cannot be found leaves the plan incomplete. The archives are static, because a dynamic library is chosen again by its install name when the executable starts. Two further inputs of that build are closed as well: the SDK headers the host runtime includes beyond the prelude's are inventoried from the compiler's own dependency report and bound as `host_runtime` in the same approval digest, and the build links with the recipe's linker, which is given no compiler runtime archive and whose dependency report is checked. When the built executable runs, the host runtime initializes OpenSSL without a configuration file, and the default trust store that `os_tls_verified` reads stays a stated input of the running program, outside every digest by decision (D-160). No command reaches this build today, because proof enumeration refuses a program with an external host operation first (`U0006`), so the binding acts on plans and refusals and the build is exercised by the back end's component tests. The umask cannot change a published generation: publication sets 0755 on directories and executables and 0644 on other files. It still applies to the files Kamotsu writes in place, such as the locks. The regression plans one package under two environments that differ in every listed input and requires equal digests, then releases it under both. It compares executable bytes and verdicts in every case, and the Ofuda and evidence only when both runs start from empty caches, for the reason given under R13. [Inputs outside the plan](../../kotowari/05-toolchain.md#23-inputs-outside-the-plan)

**Shared proof witnesses (R13).** For `makoto-linear/3`, a candidate witness is keyed by toolchain and producer version, profile, regenerated base, obligation ID and goal digest. A cached witness saves search only after it replays against the verifier-selected goal. A corrupt entry is discarded. A corrupt witness supplied to `verify` causes refusal. Replay makes a cached witness safe. It does not make it unique: doubling the weights of a valid linear contradiction gives a second valid witness, and a cache that holds it supplies different evidence bytes, and so a different Ofuda, for the same plan. A verdict cannot change this way. A claim of byte-for-byte reproduction can. Milestone 9 makes selection deterministic. The producer writes witnesses in one normal form, and a release that claims to reproduce an earlier one is given that release's evidence digests and treats any other cached candidate as a miss. The regression holds two valid witnesses for one goal. Native base and certificate (`crates/kamotsu/src/native_proof/mod.rs`)

**Checked generations (R12).** A release is staged and compared, under the writer lock, with any existing generation of the same Ofuda digest: the complete inventory without following links, entry types, executable bits and bytes. Before the comparison every staged entry receives a fixed mode, 0755 for directories and executables and 0644 otherwise, so the generation does not record the umask of the process that published it. An identical generation is reused untouched. A divergent one is a directory that does not hold the bytes its name certifies, and the release is refused with the first differing path named. Nothing is rewritten, because a reader may already have opened that generation. The operator removes the directory and releases again. `target/release` moves by one atomic rename. The generation it pointed to before stays until the next publication, and the report names the immutable `target/releases/<digest>` path so that a verifier or installer can pin it. Reader leases replace the keep-one rule in milestone 9. A release still replays the complete linked program, checks each dependency's policy in its own scope, and builds the executable twice in fresh directories. Release (`crates/kamotsu/src/release.rs`) · Independent verification (`crates/kamotsu/src/verify.rs`)

**Shared storage (milestone 9).** One user-owned content store holds source trees and witness candidates. Writers stage privately, lock per object and install atomically. `cache gc --budget BYTES` honours registered offline roots, installed tools, current releases and live reader leases, and reports the retained excess when the budget is too small. Private build scratch stays per invocation.

**Pinned releases.** A pinned release writes a version 2 Ofuda with the canonical source lock digest and ships the lock and tracked objects in `<name>.sources/`. Its verifier regenerates the graph from the bundled manifests, rehashes every tracked file and checks the linked inputs before proof replay and artifact reproduction. `--expect-source-lock` supplies an independently reviewed digest.

## Versions as checked claims

**Declared references and edge visibility (R14).** A package opts in with `[package] strict_dependencies = true`. Every name its sources write that resolves to an item of another package then needs that package in `[dependencies]` (`K0008`): an import, a qualified name such as `Bmod::f()`, or a `mod` item. The front end records each resolution as it happens, before aliases are erased and constants inlined, so the rule sees what the source wrote. Every package that owns something in the public surface must be declared with `visibility = "public"` (`K0009`). The surface is everything in a spec file, the declaration of every public item, and the package's own definitions that those reach, private fields included. A transparent alias of another package is recorded and also followed to its target. Each diagnostic names the reference, the owning package, the manifest that should change and the route that links the owner today. For a package read from a pinned object it names a release of that package, because a consumer cannot edit a pinned manifest. A package that has not opted in compiles as before. A strict package is held to the rules wherever it is compiled, including as a pinned dependency of a consumer that has not opted in. `check --strict-dependencies` measures both rules over a whole graph without changing a manifest. On the 76 Iroha library checkouts it measured 72 packages and found two undeclared references and 83 private exposures on 38 edges. The [record](2026-12-05-kamotsu-milestone-7-iroha-references.md) holds the findings and the manifest changes. Publication will require the opt-in.

**Compatibility (R15, milestone 8).** `kamotsu compat --from OLD --to NEW` extracts the typed public surface of both versions before field visibility disappears and constants inline: exported names, signatures and reference modes, public construction and exhaustive matching, constant values, public specification functions and lemmas, modules owned, capabilities granted and the declared policy. A structural break is `incompatible`. The comparison covers complete typed entries: ghost parameters and parameter refinements, the entry state that `old` names, results, the final state of mutable referents, frames and the effects of each callable. The result type of an executable function must correspond in both directions: a client can keep a result in a mutable binding across a loop, so a wider result type loses that client a proof. A difference confined to refinement declarations over one base type is `unknown`, and a constant is compared after the erasure its uses receive. Removing a module is a break even when every item in it is private, because a client can name the module. For a changed contract it generates ordinary obligations over both frozen definitions, for every old input `x` and outcome `y`:

```text
Pre_old(x)                   ⇒ Pre_new(x)
Pre_old(x) ∧ Post_new(x, y)  ⇒ Post_old(x, y)
effects_new                  ⊆ effects_old
```

These three lines are necessary and not sufficient, and the review gave two pairs of versions that satisfy them. Changing a public specification function `rate(x)` from `x` to `x + 1` leaves every signature and implication intact and breaks a client that unfolds `rate(0)`. Narrowing the result of `pick()` from `{0, 1}` to `{1}` satisfies both implications and invalidates the old sealed example `pick() == 0`. So `compat` also proves every public unfoldable specification function equal to its old definition on the old domain, rechecks termination measures and policy, and replays the old version's sealed examples against the new one. A consuming root applies its own specification policy to every public function it links. The new closure must therefore pass the strictest such policy the old one attains: the least number of proved positive and negative examples over its public functions, and sealed contracts if the old version sealed them all.

**What each answer needs.** The result is `compatible`, `incompatible` or `unknown`, with exit status 0, 1 or 3, and only `compatible` is evidence. A structural break needs the two front ends and nothing else. A semantic break needs the old version qualified in full, the new version's specification-level obligations proved, an empty assumption ledger on both sides, and a closed counterexample to a public preservation goal that the embedded checker replays. The counterexample comes from an untrusted bounded search, and a hit counts only after that replay. `compatible` needs both versions qualified in full and every comparison obligation replayed. Anything less is `unknown`, and no certificate is written. Where the new version narrows a function's outcomes and the two postconditions were not proved equivalent, the certificate lists the function under `narrowed`.

**Certificates.** The two inputs are frozen closures: a directory of sources, or with `--subject NAME` one pinned package of a root's source lock, read from the lock and the object store alone. A certificate is a directory `DIR/<old>/<new>/<certificate>/` that holds one canonical record and the native evidence of every row. `compat --replay` checks it against the same two inputs from that evidence, without search. The record binds both frozen closures, the baseline, the toolchain build and the checker schema, so a genuine certificate for one pair of versions cannot be attached to another pair or read in the reverse direction. A new module is a compatible change that can still collide in a consumer's root, so the report lists added module names and each consuming root rechecks ownership before it substitutes. The claim covers expressed contracts. Timing and behaviour that no contract mentions still need a human.

**Floors (R15).** `kamotsu test --bounds` checks and tests the root with each direct registry range of its own manifest forced to its floor, one at a time, and then with all floors together. The floor is the inclusive stable endpoint the range states. `*`, an upper bound alone, a strict `>` and a prerelease endpoint state none, and such a range fails its cases. Each case is resolved afresh offline, and everything that is not forced is chosen as an ordinary resolution chooses it. The case's lock is written under `target/kamotsu/bounds/v1/<run>/` before anything is compiled, and the case compiles exactly that lock. The run identity binds the root's frozen closure, the active source lock, the index, the proof lock, the toolchain build and the pins, so a repeated run finds its cases and a changed input starts a new directory. Every case runs, also after a failure, and neither active lock is written. Publication will require a passing run for every range a package advertises.

**What the resolver does with this.** `update --preview` gives every package whose pin or version the proposal changes one row: certified compatible, certified incompatible or unchecked. A label comes from replaying the certificates found under `--cert-dir` against exactly the old and new closures of that package. A missing, invalid or foreign certificate leaves the row unchecked, and two valid certificates that disagree stop the preview. The labels and the deciding certificate are part of the proposal digest, so an approval does not survive a changed label. A consuming root that sets `[updates] require_certified = true` in its `Kotowari.toml` refuses to apply a proposal unless every row is certified compatible (`K0012`), and the preview still shows it. The key is read from the consuming root alone, stays out of the package policy digest and is refused in a verifier policy. Publication will enforce the version bump the certificate supports. Making certification mandatory for every automatic selection is deferred until the catalog libraries carry certificates, because until then it would refuse every upgrade.

## Registry, review, publication and installation

These are milestones 10 and 11 and depend on one decision the owner has to make: the trust root.

Each scope has a stable identity with delegated publisher keys. Registration reserves case-folded and hyphen/underscore-equivalent spellings. Ownership transfers and key rotations are signed and public. A publisher signs the coordinate, version, commit, tracked tree and release descriptor. Mirrors serve digest-addressed objects and signed, numbered checkpoints under a trust root the consumer pins. A consumer refuses a checkpoint older than the one it last accepted for new selections, and refuses two checkpoints that carry the same number. A signed yank excludes new selections. A signed advisory or key revocation can block deployment under the consumer's policy while historical reproduction from exact locks stays possible, and installation needs revocation information newer than the release. Signatures reuse Ofuda's detached-signature format and the reviewer keys that verifier policies already name.

`review sign PROPOSAL` endorses the starting lock, the proposed lock, the diff, the advisory snapshot and the review policy. `update --apply DIGEST --review FILE` checks the reviewers and compares the starting lock under a file lock. A new capability grant or a weaker policy needs a reviewer other than the publisher. An update endorsement never satisfies an interface attestation and never discharges a proof.

`publish --workspace --prepare` freezes exact sources, rejects path-only edges, runs `compat` against the previous release and `test --bounds`, and verifies every advertised release. Each package states where it may be published, so a private fixture in the workspace is never exposed by accident, and the eligible set is published together. Two digests with separate domains keep the index and a release from hashing each other. A source lock binds the source-selection snapshot: coordinates, commits and tracked trees. A signed publication checkpoint binds its predecessor and one envelope for each release, holding the coordinate, the selection digest, both locks, the Ofuda, the evidence and the artifact identities. `publish --apply DIGEST` moves the checkpoint with one compare-and-swap. An interruption leaves it wholly old or wholly new, and a retry is idempotent. `tool install` requires the published locks, evidence and executable, runs full independent verification under the installer's policy, installs exactly the bytes verified under that checkpoint and then switches a versioned launcher. A failure leaves the installed command as it was.

## What the adversarial review changed

Each row is a rule that revision 2 stated and a way to satisfy it while defeating its purpose. The full review and the answer to every finding are in the [round 2 record](2026-12-04-kamotsu-round2-review.md).

| Rule | Revision 2 said | Counterexample | Now |
| --- | --- | --- | --- |
| R7 | A path-only edge is satisfied when the index holds exactly one eligible release. | Yank the release the author used. A new major becomes the only eligible one and a fresh `fetch` selects it. | A reviewed binding is required whatever the candidate count. |
| R8 | An inadmissible candidate is skipped. | With the newest release missing from a partial cache, the warm machine locks an older release than the cold one. | Unavailable is undecided, unauthenticated aborts, and only an authenticated conflict is bypassed, with a report. |
| R9 | Check every record the lock holds. | Rewrite an unselected newer version, then run `update`. The check passes and the rewritten release is selected. | The whole previous snapshot is checked when supplied, and the command states its coverage. |
| R10 | Substitute the replacement for the node. | The replacement drops one dependency and needs a newer major of another. Substitution keeps the dropped edge or accepts the old major. | Rebuild the graph through the replacement's manifest, prune, then check. |
| R11 | `check`, `run`, `test` and libraries need no native tool. | `test --native` compiles harnesses on a library. Ordinary commands run Lean under the `saniwa/0.1` profile. | One approval digest with an entry for every external tool, measured or explicitly absent. |
| R11 | A plan file lets the command check the approved plan. | Yesterday's file is self-consistent and approves today's edit. | The live plan is recomputed, and a file is used only if it hashes to the expected digest. |
| R12 | A different generation is replaced by the staged bytes. | A verifier has opened the certificate of the generation being replaced, or of one being deleted. | Refuse, rewrite nothing, keep the previous generation. |
| R3 | Kamotsu reads five variables. | `ELAN_HOME`, two Saniwa timers, `MAKOTO_BLST_PREFIX` and Git through `PATH` were not on the list. | Inputs are listed per process across the toolchain. |
| R13 | Compare every published byte across two environments. | Two valid witnesses for one goal give two Ofudas for one plan. | Verdicts and executables always, evidence under empty caches, deterministic selection in milestone 9. |
| R15 | Three implications and equivalent public predicates. | A changed unfoldable specification function, and a narrowed result that invalidates an old sealed example. | Complete typed entries, equality of unfoldable functions, replay of old examples, `unknown` when undecided. |
| R18 | The index and a release never hash each other. | The source lock binds the index, the Ofuda binds the lock, and the index lists the Ofuda. | Two digests with separate domains and a signed checkpoint over release envelopes. |

## Where the two positions differed

| Topic | Codex position | Claude position | Adopted |
| --- | --- | --- | --- |
| Variants of a package | Separately named package roots | A closed set of named configurations selected by the root | Package roots (R16). It needs no mechanism and every variant is a proved release. |
| Plan approval | A toolchain receipt file and a plan file | One digest, checked before proving | One approval digest over the source plan and the measured tools, with an optional plan file. The measured recipe is the receipt. |
| Compatibility in the resolver | Select above the floor only along certified edges | Check at publication | Labels in the preview and a policy key now. Mandatory certification once the catalog has certificates. |
| Imports | `visibility` on edges, private by default | Direct-dependency imports | Both (R14). |
| Names | Owner scopes with delegated keys | Origin binding and continuity | Continuity now (R9). Scopes with the signed registry. |
| Order of work | Release generations and plan approval first | Replacement and plan approval first | Milestone 5 takes replacement and plan approval. Milestone 6 takes the generation and registry defects. |

## Questions for the owner

- **Should `build --release` be locked by default?** Today it rewrites `Kamotsu.lock` unless `--locked` is given. The Codex position makes locked the default and leaves lock changes to `prove`. It is the safer default for CI and it changes an established workflow, so it waits for a decision.
- **The trust root for a signed registry.** Milestone 10 needs to know who holds the root keys and how recovery works.
- **Names** for the registry and the linker driver remain open (Q-1 in the decision log).

## Delivery and acceptance

| Order | Deliverable | Test that earns the next step |
| --- | --- | --- |
| 1 | Read-only `plan` and `why` over path libraries, on the compiler's own graph. | The Iroha fixture identifies the direct and transitive SHA-2 edges. The diamond keeps one node and both incoming edges. Conflicts name both declarations. Planning leaves locks untouched and works with Lean hidden. **Qualified.** |
| 2 | Per-root workspace scheduling, build explanations and a shared witness store. | A root has the same plan digest alone or beside another root. A second checkout of `transfer` replays all 28 obligations with zero searches. A same-timestamp edit invalidates the affected inputs. A tampered bundled proof fails verification. **Qualified.** |
| 3 | Exact-pin fetch, previewed updates and portable source bundles. | The pinned Norito, SHA-2 and SIMD UTF-8 sources reproduce the linked inventory offline after relocation. A swapped edge or an altered input is detected. **Qualified.** |
| 4 | Registry ranges and a restricted source generator. | A conflicting diamond explains both constraints. Reordering the index gives the same solution. A stale approval is refused. The Vesta generator is blocked from undeclared reads and writes. **Qualified.** |
| 5 | Local replacement, plan approval and the environment inventory. | On Iroha, replacing `sha2` with an edited copy shows the new digest on every path and leaves both checkouts untouched. A wrong name, an unused replacement, an excluded range, a replacement that needs a newer major than the lock holds and `--workspace` are refused. A replaced plan cannot release. On `transfer`, the approval digest for `build --release` admits that command and no other class, a stale but self-consistent plan file is refused, and a one-byte edit is refused with the file named and with zero proof searches, generator runs and compilations. A release under a hostile environment matches a clean one in executable bytes and verdicts, and in every byte when both start from empty caches. **Passed.** |
| 6 | Checked release generations, reviewed bindings for path-only edges, index continuity, advisories and admissible backtracking. | A divergent generation is refused with nothing changed, an identical one is reused, and the previous generation outlives one publication. A path-only edge without a binding is refused with one candidate and with two, in both index orders, and `--pin` binds it. A rewritten record, a removed record and a moved origin are refused, including a rewritten unselected version when the previous snapshot is supplied. A yanked or advised locked release fails `audit --index`. A newest release that needs another toolchain is bypassed with a report, an unavailable one stops the resolution, and a digest mismatch aborts it. **Passed.** |
| 7 | Editable roots with registry dependencies, direct references and edge visibility, updates of several named packages. | `examples/norito` consumes locked registry libraries through real registry declarations without being published. Strict-reference diagnostics are measured on Iroha and its manifests gain the missing edges. A full `check` with enforcement on is required of a proof-qualified root. A private dependency's type in a public signature is refused. Two packages that each fail to update alone update together, and a third pin is preserved. **Passed.** The two Iroha edges are delivered as patches for the libraries' owners. |
| 8 | `compat`, `test --bounds` and compatibility labels in the preview. | `compat` answers `compatible` for a comment-only edit of `examples/transfer`. It answers `incompatible`, with a checked counterexample, for the loss of the failed-transfer balance guarantee and for a changed public `sorted` in `examples/search`. A changed unfoldable specification function and an invalidated sealed example are each `incompatible`. A Norito fixture that uses a SHA-2 function above its declared floor fails `test --bounds`, and the individual and joint floor locks are kept. **Passed.** |
| 9 | Shared source storage, `cache gc`, reader leases, deterministic witness selection and concurrent workspace execution. | Two `transfer` builds and a reader that holds a lease on the first generation are synchronized across a collection that starts with reclaimable bytes above the budget. The exact set of survivors is asserted, the reader completes and an offline-pinned Norito bundle survives. Two valid witnesses for one goal give the same evidence bytes. |
| 10 | Signed local registry with scopes, review records and atomic publication. | A staged batch that includes `iroha_pasta` reproduces its Vesta outputs. A changed generator pin invalidates the review. A publication interrupted immediately before or immediately after the switch leaves the checkpoint wholly old or wholly new, and a retry is idempotent. A mirror serving an older checkpoint cannot authorize a new selection, and two checkpoints with one number are rejected. |
| 11 | Verified tool installation. | A packaged `transfer` installs on arm64 macOS with resolution disabled. After each refused install, for a missing proof lock, a revoked publisher and an altered executable, the previous launcher still runs. |

Rows 1 to 4 record qualification runs whose measurements follow. Two limits apply to them. The Iroha `check` stops at six `U0006` host operations whose proof rules are open, so it qualifies the graph and the front end and is not a proved root. The catalog pins have moved since the Norito bundle was measured, and the commands under each heading reproduce the measurement at the pins it names. The `shared_witnesses` qualification used to return success without running on a host that lacks the native tools. It is now ignored by default with the requirement as its reason, and a run that names it on such a host fails.

Deferred, with the reason: a hosted registry until the signed local protocol passes its mirror and recovery tests. Native dependency plug-ins until the compiler has a proof model and a reproducible ABI recipe. Several versions of one package in a root, because that needs new module, obligation and certificate identities throughout the language. A cache of native objects, because proof search dominates build time today.

### Iroha verification

On 4 December 2026, both `plan` and `plan --release` matched an independent walk of the local Iroha manifests. The initial comparison checked 25 package snapshots, 524 input files, and the requested path and manifest location of all 44 dependency declarations. `why sha2 --all-paths` returned all 17 independently enumerated routes. After `iroha_primitives` added a dependency on `norito` during verification, the same comparison found 45 declarations and all 21 routes across the same 25 packages. Both runs worked offline with Lean hidden and preserved every package lock.

On a frozen copy of the updated inputs, the old and new loaders passed the same 62 modules to the same compiler and produced byte-identical linked Core (8,966,480 bytes, `sha256:4775888b00ced86b0c06ad3d74b565bd962f6fa75007d23a295f7a9737a83dfc`). Their 526-file inventories, module order, interfaces, and policies and capability records for all 24 dependencies also matched. The earlier 61-module snapshot likewise produced identical Core. On both snapshots, `check` completed the front end and reported `U0006` for six external host operations whose compiler proof rules remain open.

The exact-pin milestone also rechecked the editable Iroha checkout. An independent manifest walk matched all 28 selected packages, 51 declared edges, and 24 paths from Iroha to SHA-2 reported by `plan --release` and `why sha2 --all-paths`.

### Transfer release in two checkouts

Two independent Git checkouts of `f9909a509106b9baca22e6a8379c9e8a44a84ebcb2e83c835b4add4b19f7c964` started with the same `examples/transfer` sources and separate, empty package targets. The second checkout's input timestamps were changed. Both ran the same immutable Kamotsu executable with Lean hidden and a fresh shared user cache. Each ran `build --release --native-proofs` to select native production over the fixture's committed Lean lock.

| Release | Proof searches | Witness replays | Cache hits | Witness bytes written | Witness bytes retained | Elapsed |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| First checkout | 28 | 28 | 0 | 8,953 | 8,953 | 55.1 s |
| Second checkout | 0 | 28 | 28 | 0 | 8,953 | 82.5 s |

The source plan digests matched. The lock, executable, Ofuda and all bundled evidence were byte-identical across checkouts. Both runs reproduced the executable in two fresh directories. The elapsed times cover the full releases on a host running concurrent tests. The warm release took longer overall in this measurement.

Independent verification accepted all 28 bundled witnesses and reproduced the executable. Editing a literal in `src/main.mkt` and restoring its timestamp changed the proof base. The next release ran 28 searches, and `why --rebuild native` named the file, both content digests and `check` as the first affected step. Corrupting a bundled witness caused verification to refuse the release with `O0804`, even with the shared cache populated.

Run `cargo test --locked --offline -p kamotsu --test shared_witnesses -- --ignored` on arm64 macOS with the configured Xcode tools to repeat the two-directory release, replay and corruption checks.

### Relocated Norito source bundle

The catalog pins Norito `00df9543`, SHA-2 `cd075577` and SIMD UTF-8 `09845600`. Norito declares both dependency edges. The installed compiler exported the graph from fresh checkouts of the three public repositories and verified these bundle identities.

| Measured input or output | Value |
| --- | --- |
| Packages / declared edges / linked files | 3 / 2 / 409 |
| Canonical source lock | `sha256:8c70f18d65d31e35fe7ff70c0195c07f06cca738088698395e8e1a4b0d15873e` |
| Linked source tree | `sha256:8f584e38e9aaf70288fbe113d5ff4b922bbc6639e466fb33bd27d4d62d638a5d` |
| Compiler Core | `sha256:f578fa16548253868a9e55483144320685cb8c29185eaa7d3a96c55f2ba6c79b` |

The regression independently compiles Git archives of the same commits through the editable-package loader. It compares the tree, linked file count and Core, then swaps the two edge mappings and checks that verification rejects the change. To reproduce it with the pinned Git objects available locally, run the following commands from the Makoto checkout.

```sh
cargo test --release --locked --offline -p kamotsu --test source_bundles pinned_norito_bundle -- --ignored --nocapture
cargo test --release --locked --offline -p kamotsu --test source_updates
```

The second command also releases a two-package fixture, runs its locked rebuild, moves the release away from its original sources and verifies its bundled proof. Changing a tracked README or supplying the wrong source lock causes refusal. [Native Norito coverage and release policy](../native-proof-tasks.md#current-norito-library-pin)


### Registry range qualification

The integration fixture publishes real local Git commits. Its root picks both `left` and `right`. The newest `left` wants `leaf ^2`, while `right` wants `leaf >=1.2, <2`. With `left 1.0.0` available, resolution backtracks to that release and selects `leaf 1.10.0` ahead of `1.2.0`. Reversing every package record and its field order yields the same reviewed index digest, identical source lock bytes and the same release plan digest in separate directories. The released fixture can be verified after removing its index and source checkouts.

With only `left 2.0.0` available, both index orders produce the same refusal. It names `left/Kamotsu.toml [dependencies.leaf]` on the route through `root@1.0.0 -> left@2.0.0` and `right/Kamotsu.toml [dependencies.leaf]` on the route through `root@1.0.0 -> right@1.0.0`, alongside the two requirements. The failed fetch leaves the source lock absent.

```sh
cargo test --locked --offline -p kamotsu --test source_updates registry_ranges::reordered_index_resolves_to_identical_locks_and_plans -- --exact
cargo test --locked --offline -p kamotsu --test source_updates registry_ranges::conflicting_diamond_explains_both_declaring_paths_and_ranges -- --exact
cargo test --locked --offline -p kamotsu --test source_updates registry_ranges::targeted_update_preserves_unrelated_versions_and_rejects_stale_review -- --exact
```


### Vesta generator qualification

The catalog revision of `iroha_pasta` ships its generator declaration and 899-byte Wasm tool. In a fresh checkout, `kamotsu generate --check` reproduces the Vesta implementation and specification from the Pallas sources. The regression also deletes both outputs, regenerates the original 8,725-byte implementation and 2,148-byte specification, and compares the compiled Core with the original.

Removing `src/pallas.spec.mkt` from the inputs and updating the input pin caused an undeclared-read refusal. Removing `src/vesta.spec.mkt` from the outputs caused an undeclared-write refusal. Both refused runs preserved both existing output files. A separate dependency fixture tests a pinned release, locked rebuild and independent verification after moving the release away from the source checkouts. [Fresh checkout and qualification commands](../../libraries/generators/iroha_pasta/README.md)

### Milestone 5 qualification

Commit `68f74ea` on `kamotsu/replace-and-plan-approval`. On 4 December 2026 the reviewer ran the unit tests and seven integration targets on that commit: 267 tests passed and none failed. The arm64 release and hostile-environment tests ran with Xcode and Lean present.

**Replacement on Iroha.** The measurement used the editable Iroha checkout, which other work was changing at the time, so the digests identify that moment only. The root has 38 packages and 63 dependency declarations. `why sha2 --all-paths` lists 24 paths from `iroha`. With `--replace sha2=COPY`, where the copy is SHA-2 with one constant changed in `src/sha2.spec.mkt`, the same 24 paths are listed and every one is marked as replaced.

| Plan | Source plan digest for `plan --release` |
| --- | --- |
| Unreplaced | `sha256:063b9525aa2a61deea1f132e012029553555e6cedf110c90cff88099fee22967` |
| With the replacement | `sha256:49c5d8c571399cc27c7c3aa4488a30dcf9527005e34fc4a04ab90cdf7a5cfa79` |

`--replace sha3=COPY` is refused because the directory holds `sha2`. Replacing `norito` in the SHA-2 root is refused as unused. The status of the Iroha and SHA-2 checkouts was identical before and after.

**Plan approval on `examples/transfer`.** A scratch copy keeps the fixture's Lean lock, so the release needs both the native recipe and the Lean kernel.

| Step | Result |
| --- | --- |
| `plan --release --resolve-tools` | Approval digest `sha256:607e790d…c31fa33c` for `build --release`, with Lean 4.30.0 measured |
| `check --expect-plan` with that digest | Refused, exit 1. The message says the digest belongs to `build --release` and that `check` needs the digest printed for `check, run, test` |
| `build --release --expect-plan` with that digest | Accepted and published, exit 0 |
| The same plan after the release rewrote `Kamotsu.lock` | Unchanged approval digest |
| One byte of `src/bank.mkt` changed, timestamp restored, same command | Refused, exit 1, naming `src/bank.mkt` with both content digests and `check` as the first affected step. No step ran and `target/release` still names the earlier generation |

The refusal took about 90 seconds on a host that was busy with other builds. That time is the measurement of the Lean installation and the native tools, which the command needs before it can compare.

The regressions cover the rest of the contract on fixtures: replacement on every declaration of a diamond, the unused, pruned, duplicate, root and `--workspace` refusals, a pinned root whose lock holds an older major than the replacement needs, plan files that are stale or edited, an unmeasurable Lean kernel that is never replaced by null, wrong-class digests on a library and a binary, and a release under two environments that differ in every listed input. Each refusal is checked for the absence of a front-end pass, a witness-cache record, native code generation and a generator run.

```sh
cargo test --locked --offline -p kamotsu --test replace_and_approval
cargo test --locked --offline -p kamotsu --test package_plan
```

This qualification stated three limits. They were closed on 5 December 2026 on `kamotsu/close-milestone-5-6-limits`, cut from `631c720`, together with the umask and the skipped qualification. Each closure has a regression that fails without its fix.

- **Host libraries of checked builds (R3, D-79).** The approval digest of `build` and `test --native` binds the headers and static archives of OpenSSL and blst by content. Two blst prefixes with the same bytes give one approval digest. A changed archive changes the digests of `build` and `test --native` and of no other class, and `build --expect-plan` under the other prefix is refused with `K0007` naming `lib/libblst.a` before the front end runs. An empty prefix makes the checked classes unavailable. A process that plans several roots gives each root the libraries of its own needs alone. The qualification took 211 seconds.
- **The Lean kernel (R11, D-80).** The limit said the proof run measures the kernel a second time. It does not: Saniwa takes one inventory for the process and accepts it only at the pinned digest, so the gate and the run held one value and a comparison of their records could not fail. An approved command that ran Lean now takes a second inventory after the proof run. With a file added to a private copy of the 2.5 GB installation after the gate reported a match, `check --expect-plan` and `build --release --expect-plan` are each refused with `K0007`. Outside Kamotsu's work area under `target/kamotsu`, the package is identical before and after each refused release, both a first release and one that follows a published generation: no lock is written or rewritten, `target/release` does not move and no generation appears. An approved command elaborates its replay base afresh and keeps no copy of it, as a release does, so it neither reuses a base that an earlier run cached under one inventory nor leaves one for a later run. An approved command and a release also get no receipt for their base from Saniwa (`Base::build_generated_live`), so a process killed before its second inventory, a withdrawal that fails and a preparation that fails after elaboration leave none of that run. The sources of the qualification are unique to each run of it, and no receipt appears for an approved command that passes or is refused. A receipt is named by the base's manifest, so a copy with the same manifest that a command without approval cached holds one: an approved command that passes leaves that receipt as it was, and one that is refused withdraws it while the copy stays; a later command that caches the same base issues it again. A command without approval, other than a release and `verify`, keeps a copy for later runs, and its receipt outlives an approved process killed before its second inventory and a withdrawal that fails. A change that is restored before the second inventory is not detected, and the qualification does not show that the inventory follows the last replay: the call sites fix that order.
- **Replacement path dependencies (R10, D-81).** A replacement in a pinned root that declares `leaf = { path = "../bar" }`, a nested path or a path above the catalog is refused with the declaration named.
- **Published modes (R3, R12, D-82).** One library released under umask 022, 077 and 027 has the same generation name and the same mode on every entry. Without the fix the 077 and 027 generations differ. A generation that an earlier Kamotsu published under umask 077 or 027 is refused as differing in a permission bit, and is not rewritten. The modes are set through descriptors opened without following links, starting at a descriptor of the stage root that the release has held since it created that directory for its owner alone. A link put in a staged entry's place is refused and the file it names keeps its mode. A stage path that leads to another directory is refused before a mode changes. A directory of 1,500 entries is published with one descriptor open per level. An existing generation that cannot be read is reported as an access error. These steps guard the mode change; a user who can write the release's scratch directory under `target/kamotsu` can still change what is published.
- **Skipped qualifications (D-83).** The tests that need the Xcode tools or Lean are ignored with the requirement as their reason. Each test target runs its own executable with the tool hidden and requires that the qualification is listed as ignored and fails when it is named.

With every qualification asked to run on the tree that holds the review corrections, on arm64 macOS with Xcode, Homebrew OpenSSL and Lean 4.30.0 present, 319 Kamotsu tests passed and none failed: 233 unit tests with two maintainer-only Lean exports ignored, and `source_updates` 33, `gate` 14, `replace_and_approval` 13, `package_plan` 10, `generator` 5, `source_libraries` 5, `build_history` 2, `shared_witnesses` 2 and `kernel_recheck` 2. The 18 unit tests of the back end, the 25 of Saniwa and the 10 host-runtime component tests passed as well. The kernel qualification runs ten commands against the copied installation, three of them plans, and takes eight to nine minutes.

```sh
cargo test --locked --offline -p kamotsu --test replace_and_approval -- --include-ignored
cargo test --locked --offline -p kamotsu --test kernel_recheck -- --include-ignored
cargo test --locked --offline -p kamotsu --test build_history
```

Settled after the closure (D-159 to D-162): the SDK headers that the host runtime includes beyond the prelude's are in the approval digest of the checked classes, the checked host link has no compiler runtime archive among its inputs, and a checked executable loads no OpenSSL configuration file. The trust store that `os_tls_verified` reads when a checked executable runs is in no digest, by decision: it is an input of the running program. The kernel qualification needs Lean and is not run by the package-test workflow. No command reaches the checked host build of a program with an external host operation, because proof enumeration refuses it first with `U0006`, so the host-library binding is qualified on plans, on refusals and on the back end's component tests. The package-test workflow runs the test targets with native qualifications reported as ignored. The hosted runner does not resolve recipe `cc-macos-arm64/1` due to its Apple clang resource directory.

### Milestone 6 qualification

Commit `8887ab3` on `kamotsu/checked-publication-and-index-rules`. On 4 December 2026 the reviewer ran the unit tests and five integration targets on that commit: 269 tests passed and none failed. Every registry fixture publishes real local Git commits and runs with the network unavailable.

| Rule | What the regressions establish |
| --- | --- |
| R12 | An identical generation is reused and keeps its directory and file inodes. An edited byte, a removed file, an extra file, an extra directory, a changed executable bit, a file replaced by a directory, a file replaced by a link and a generation replaced by a link are each refused with the first differing path named. After each refusal the divergent generation, the `target/release` link and the other generations are unchanged, and the release succeeds once the directory is removed. The previous generation survives one publication and is removed by the next. |
| R7 | A path-only edge without a binding is refused with one eligible release and with two, in both index orders, and no lock is written. A range in the root manifest binds it and a range in another package does not. `--pin` binds it, a later plain `fetch` reproduces the pin after the release is yanked, and updating the package needs a new pin. An update whose newest release adds an unbound path-only edge stops, where it used to propose an older release. |
| R8 | A missing newest candidate stops the resolution as undecided although an older commit is available. A candidate whose bytes fail their digest aborts it. A foreign toolchain, a binary in a library position and a module claim are bypassed, the bypass is printed and recorded on success, and a move below the locked version is labelled a downgrade. |
| R9 | A changed revision, a changed digest, a removed record and a moved origin are refused by `registry diff`, `fetch`, `update --preview` and `update --apply` before any acquisition, with the lock bytes unchanged. With `--previous-index`, a rewritten newer version that the lock never selected is refused before `update` can select it. Without it the command reports how many locked records it checked and that unselected history was not checked. |
| R17 | `audit --index` exits 1 for a yanked, advised or unknown locked release and still prints the capability and ledger audit. The update proposal digest covers notices, bypasses, downgrade labels, operator pins and the continuity coverage. |

```sh
cargo test --locked --offline -p kamotsu --lib release::tests
cargo test --locked --offline -p kamotsu --test source_updates registry_ranges
```

Two limits remain. Keeping the previous generation gives a reader a window of one publication, so a verifier that pauses across two publications can still lose a file until milestone 9 adds leases. Acquisition over a live network was not exercised, because every fixture is local.

### Milestones 5 and 6 together

Commit `422e965` on `kamotsu/design-and-milestones-5-6` merges the two. On the merged tree 295 tests passed and none failed: 217 unit tests with two maintainer-only Lean exports ignored, and `source_updates` 33, `gate` 14, `replace_and_approval` 10, `package_plan` 10, `generator` 5, `source_libraries` 5 and `build_history` 1. The `utf8_words` and `crc_loop` targets were not run, because they read library checkouts that a fresh worktree does not have.

### Milestone 7 qualification

Commit `61f564c` on `kamotsu/milestone-7`. On 5 December 2026 the reviewer ran, on that commit, the `ofuda` unit tests, the `makoto-front` suites, and the `kamotsu` unit tests with thirteen integration targets: 511 tests passed and none failed.

| Tests | Passed |
| --- | --- |
| `ofuda` unit tests | 74 |
| `makoto-front` unit tests and six suites | 66 |
| `kamotsu` unit tests, with two maintainer-only Lean exports ignored | 224 |
| `source_updates` | 41 |
| `editable_registry` | 20 |
| `declared_references`, `editable_updates`, `gate` | 14 each |
| `package_plan`, `replace_and_approval` | 10 each |
| `editable_release` | 7 |
| `generator`, `manifest_profile`, `source_libraries` | 5 each |
| `build_history`, `order` | 1 each |

The one `source_bundles` test needs the pinned Git objects and stayed ignored. `utf8_words` and `crc_loop` were not run, as before. The measurements below used a release build of the same commit with Lean and elan outside the tool path. Every registry was a directory of local Git commits, and no command was given `--online`.

**Declared references on Iroha.** The 76 library checkouts were frozen with `git archive`, and `check --strict-dependencies` ran on 14 roots that together reach all 76 packages and 171 dependency declarations. [The record](2026-12-05-kamotsu-milestone-7-iroha-references.md) lists every finding and the frozen commits.

| Libraries | Measured | Undeclared references | Private exposures |
| --- | --- | --- | --- |
| As frozen | 72 of 76 | 2 | 83, on 38 edges of 19 packages |
| With the two missing edges | 72 of 76 | 0 | 83 |
| With strict manifests and the 38 edges public | 72 of 76 | 0 | 0 |

The missing edges are `iroha → iroha_primitives` and `iroha_core → byteorder`. Four packages fail the ordinary checks at their frozen commits and could not be measured: `iroha_config_base`, `iroha_config` and `iroha_p2p` behind it, and `ivm`. The library repositories were not changed. The two edges, and the opt-in for the 72 measured packages, are patches against the frozen commits for the libraries' owners.

**The Norito example through registry declarations.** A scratch copy of `examples/norito` sets `strict_dependencies = true` and declares `norito = { registry = "example", version = "^0.1" }`. The committed example keeps its path declaration, because other flows read that manifest. `fetch --index FILE --expect-index DIGEST` wrote a format 3 lock with one editable package and three pins, and the root was then copied away from the registry directory, so every later command had only the lock and the object store. Two registries were used.

Run A publishes the catalog's pinned commits unchanged: Norito `cf2f34d`, SHA-2 `b6d8dbc` and SIMD UTF-8 `0984560`. Norito's own declarations are path-only there, so the fetch is refused under R7 with no lock written, and succeeds with `--pin sha2=0.1.0 --pin simdutf8=0.1.0`. Run B publishes one scratch commit on each library's previous pinned commit (Norito `5d44e69`, SHA-2 `c73c4b9`, SIMD UTF-8 `0984560`). The commit changes only `Kamotsu.toml`: it sets `strict_dependencies = true`, and in Norito it declares both dependencies by registry range with `visibility = "public"`.

| | Run A: pinned commits unchanged | Run B: strict manifests and registry declarations throughout |
| --- | --- | --- |
| `check --strict-dependencies` | 4 packages measured. 4 private exposures, all in `norito`, none in the root | 4 packages measured, no finding |
| Compiler Core | `sha256:8cbc9ceb6e97079bc3309848eaec09035d34e13f1d985f7418d8909151f87c9c`, equal to the path-based example at the same commits | `sha256:977bd18b6180e468b55366a6d1253ce3dab9250ca060cd1a3a0631126130095d` |
| Obligations | 2,801 accepted. 2,801 searches on the first run, then none and 2,801 cache hits | 2,757 accepted. 2,757 searches on the first run, then none and 2,757 cache hits |
| `check` | Exit 1 with the 15 policy diagnostics of the path-based example | Exit 0: 147 functions, 83 specification functions, 2 lemmas, 166 examples |

Run B is the full `check` of a proof-qualified root with enforcement on in every package. Run A's refusal is not a milestone 7 result. At the current pins three public functions have no examples (`frame::extend_crc_range`, `frame::inspect_header_bounded` and `sha512::update_prefix`), and the example's specification policy refuses them in the path-based example with the same 15 diagnostics. The checks left both locks unchanged.

Two controls stop before any proof runs. In run B's root, adding `mod sha512;` gives `K0008` at `src/main.mkt:4:1`, with the route `norito_example → norito → sha2`. A third registry, whose Norito keeps `sha2` private, gives `K0009` at `dependencies/norito/src/sha256.spec.mkt`, where `sha256::schema_hash` exposes `sha2::finished`, and names a release of `norito` as the remedy.

**Release and verification in place.** In run B's root:

| Step | Result |
| --- | --- |
| `build --release` | A version 3 Ofuda, `sha256:fae10f51…1c5282f6`, with 2,757 obligations proved and none assumed or open. `sources.lock` holds the lock digest `sha256:5cbb34d8…ce68c1e3`. The generation holds the executable, the Ofuda and the evidence bundle, and no `.sources` sidecar |
| `verify` in the root | Accepted. Accepted again with `--expect-source-lock` and the lock digest |
| `verify --expect-source-lock` with another digest | Refused with `K0003` before compilation |
| `verify` in run A's root, which holds another format 3 lock | Refused with `K0003`, naming both digests |

**Joint update and reconciliation.** A second snapshot of run B's registry adds Norito 0.1.1 and SHA-2 0.1.1, which are scratch manifest commits on the current pins.

| Step | Result |
| --- | --- |
| `update norito sha2 --index NEW --expect-index DIGEST --previous-index OLD --preview` | Both targets move from 0.1.0 to 0.1.1. Continuity is checked over the full history of the three locked records |
| `--apply` with the proposal digest | The lock changes in the two pins, the two versions and the index digest. The SIMD UTF-8 pin is byte-identical |
| `verify` of the earlier release | Refused with `K0003`: the root now selects another lock |
| `check` | Core `sha256:8cbc9ceb…`, the program of run A. 2,801 obligations accepted with no search, and the same 15 policy diagnostics |
| Root request edited to `~0.1.1`, then `plan` | Refused with `K0003`, naming the changed request and `kamotsu update --index FILE --preview` |
| `update --index NEW --expect-index DIGEST --preview` with no name, then `--apply` | The proposal lists the request at `Kamotsu.toml:24:1` and moves no version. The lock changes in that one line, and `plan` loads again |
| The same preview again | Refused: the requests match the lock and there is nothing to reconcile |

Either Norito package could have moved alone here. The regressions establish the stronger clause on fixtures: two packages whose newer releases each need the other's are refused one at a time, with the blocking declaration named, and move when both are named, while a third pin keeps its commit and digest. They also cover a conflict between two registries, which lists every request for the package in either parent order, and a strict library inside a consumer that has not opted in, which `check`, `run`, `build`, `test`, `prove` and `build --release` each refuse with no proof run. For a release, they cover another commit of the same version with identical linked inputs, the same pins under another index digest, a missing lock, and version 1 and version 2 certificates beside a format 3 lock, each refused before compilation.

```sh
cargo test --locked --offline -p kamotsu --test declared_references --test editable_registry --test editable_release --test editable_updates
cargo test --locked --offline -p kamotsu --test source_updates registry_ranges::joint
```

These limits remain.

- The Iroha libraries are unchanged, four of their packages are not measured, and the example passes its specification policy only at the previous library commits.
- Stored proof scripts are counted and not examined. An own definition that several public items reach is opened once, so the occurrence count of a finding can be understated. `plan` does not show strictness or visibility.
- When a held package blocks a target, the report says to name it as well. The update does not read that package's other releases to learn whether one of them frees the target, because that would mean acquiring them. Applying an update is refused when the store has been pruned since the preview, because applying acquires nothing.
- A version 3 certificate is not portable and does not say where the root came from. A release of a format 3 root under the Lean profile has no kept regression, and the binary-root regression returns success without running on a host that lacks the native tools.
- An update of an editable root with `--online`, a symlinked editable directory, and acquisition over a live network were not exercised.
- The contract was reviewed as an adversary before implementation. The release-certificate and editable-update parts were then reviewed line by line by the manager only, because the second reviewer was unavailable.

### Milestone 8 qualification

Commit `e2d15a5` on `kamotsu/milestone-8`, which also holds milestone 7 and master at `fd1285e`. On 5 December 2026 the manager ran, on that commit, the `ofuda`, `ukehi`, `makoto-front` and `makoto-interp` suites, and the `kamotsu` unit tests with sixteen integration targets: 808 tests passed and none failed. The [review record](2026-12-05-kamotsu-milestone-8-contract-review.md) holds the contract, both reviews of it, the corrections found while building, and the findings of each delivered package's review with their answers.

| Tests | Passed |
| --- | --- |
| `ofuda` unit tests | 77 |
| `ukehi` unit tests and twelve suites | 144 |
| `makoto-front` unit tests and seven suites | 90 |
| `makoto-interp` unit tests and four suites | 51 |
| `kamotsu` unit tests, with two maintainer-only Lean exports ignored | 257 |
| `source_updates` | 41 |
| `compat` | 22 |
| `editable_registry` | 20 |
| `declared_references`, `editable_updates`, `gate` | 14 each |
| `bounds`, `package_plan`, `replace_and_approval` | 10 each |
| `compat_labels` | 9 |
| `editable_release` | 7 |
| `generator`, `manifest_profile`, `source_libraries` | 5 each |
| `build_history` | 2 |
| `order` | 1 |

With the qualifications that need the native tools or Lean asked to run, on arm64 macOS with Xcode and Lean present, the three targets that hold them passed 17 tests and none failed: `replace_and_approval` 13, `kernel_recheck` 2 and `shared_witnesses` 2. They release `transfer` on arm64 with its approval, under a hostile environment and with the checked host libraries, refuse a kernel changed during an approved proof run, and replay all 28 obligations of a second `transfer` checkout without search.

```text
cargo test --locked --offline -p kamotsu --test replace_and_approval --test kernel_recheck --test shared_witnesses -- --include-ignored
```

The measurements below used a release build of the same commit with Lean and elan outside the tool path. Every registry was a directory of local Git commits, and no command was given `--online`.

**Compatibility.** Each pair is two copies of an example, or two small library packages, with one edit. Every certificate was issued, replayed with proof search and the counterexample search switched off, and then offered for the reversed pair. The evidence cache was off.

| Pair | Issued | Replay | Rows | Reversed pair |
| --- | --- | --- | --- | --- |
| A comment in `examples/transfer` | `compatible`, exit 0 | Accepted | 28 old, 28 new | Refused, `K0211` |
| `examples/transfer` without `ensures !result ==> from == old(from) && to == old(to)` | `incompatible`, exit 1: `outcome` of `bank::transfer` | Accepted | 28 old, one refutation | Refused |
| `sorted` in `examples/search` defined as `true` | `incompatible`: `spec_equality` of `search::sorted` | Accepted | 53 old, 2 new, one refutation | Refused |
| A public `rate(x)` that unfolds to a private helper, changed from `x` to `x + 1` | `incompatible`: `spec_equality` of `api::rate` | Accepted | One refutation | Refused |
| `pick()` narrowed from `{0, 1}` to `{1}`, with the old sealed example `pick() == 0` | `incompatible`: `sealed_example` | Accepted | 5 old, one refutation | Refused |

The counterexamples are closed and replayed by the embedded checker. For `transfer` it is balances 0 and 1 and an amount of 1: the transfer fails and leaves 1 and 0. The sum is kept, so the new contract admits it, and the old one forbids any change after a failure. For `sorted` it is `[1, 0]`, and for `rate` it is `x = 0`. The comment edit needs no comparison rows, because no public entry reaches anything that changed. Each command took under a second. The largest certificate, for `search`, is a 12.5 KB record and 56 evidence files.

**Floors on the Norito example.** A scratch registry holds Norito 0.1.0, 0.1.1 and 0.1.2, SHA-2 0.1.0, 0.1.1 and 0.1.2, and SIMD UTF-8 0.1.0. Each is a scratch commit on a library commit, and each changes only the manifest, except SHA-2 0.1.2. Norito 0.1.2 is on the catalog pin `00df954`. SHA-2 0.1.0 is on `c73c4b9`, which has no `sha512::update_prefix`, and SHA-2 0.1.1 is on `b6d8dbc`, which adds it. SHA-2 0.1.2 also adds the two sealed examples of `update_prefix` that the example's specification policy requires. A scratch copy of `examples/norito` declares `norito` and `sha2` by registry range `^0.1` and calls `sha512::update_prefix`.

| Step | Result |
| --- | --- |
| `fetch --index FILE --expect-index DIGEST` | Norito 0.1.2, SHA-2 0.1.2 and SIMD UTF-8 0.1.0 |
| `test` | Exit 0. 2,813 obligations accepted and 31 tests passed |
| `test --bounds --index FILE --expect-index DIGEST` | Exit 1. `one/norito` (Norito 0.1.0, SHA-2 0.1.2) passes, with 2,773 obligations and 29 tests. `one/sha2` (Norito 0.1.2, SHA-2 0.1.0) and `joint` fail at `check` with `E0330`, `module sha512 has no item update_prefix`, each reported as `K0510` |
| Case locks | Three, under one run directory, all kept |
| Active locks | Byte-identical before and after |
| The same command again | The same run directory and case locks. No search, 2,773 cache hits, 3 seconds |

The closure identity was `sha256:5c4cecce…` with both the preliminary and the final build, and the run directory differed, because the run identity binds the toolchain build.

**The trusted goal translation is unchanged.** The seven acceptance packages were proved again with the native profile. All 317 obligation ids and goal digests equal those of the milestone 7 release build `61f564c`.

**Labels.** The preview labels were qualified by the `compat_labels` regressions, which issue real certificates with the binary under test: certified compatible and certified incompatible rows, a removed certificate between preview and apply, a certificate copied from another transitive selection, both legs of a pin-to-editable transition, refusals located at the deciding declaration, and an apply refused in a second control.

```text
cargo test --locked --offline -p kamotsu --lib --test compat --test compat_labels --test bounds
cargo test --locked --offline -p ukehi
```

**With master at `aa28a60`.** Commits `4ace295` and `e5116b0` merge master into the qualified commit. Master had gained the native-proof audits, the Makoto MCP server and the Norito string work, and then the corrections to the closure of the milestone 5 and 6 limits. On the merged tree 871 tests passed and none failed: the `ofuda`, `ukehi`, `makoto-front`, `makoto-interp`, `makoto-cgen` and `makotoc` suites, and the `kamotsu` unit tests with nineteen integration targets, the native and Lean qualifications asked to run. Six maintainer-only audits were ignored. The measurements above were not repeated on the merged tree.

These limits remain.

- `compat` decides the contracts a package states. Timing, and behaviour that no contract mentions, still need a human. A difference confined to refinements of one base type, a decrease in proved examples, and an obligation the search cannot refute are `unknown`.
- `narrowed` is derived from the supplied evidence, so a forger who can write to the certificate directory can enlarge it without changing a label.
- An invalid `[updates]` table in a pinned root's release is reported folded into `K0003`, because the pinned loader checks the file before the update policy reads it.
- A refused or stale apply leaves both locks unchanged, and the sources fetched to compute it stay in the object store.
- Conflicting valid verdicts were exercised only through an injected labeler, because a sound issuer cannot produce them. A certificate from another toolchain build was exercised by a changed `toolchain` field, not by a second build.
- No selection requires certified updates by default, and the catalog libraries carry no certificates yet. The Norito floor fixture uses scratch library commits, and the library repositories are unchanged.
