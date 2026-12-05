# Kamotsu milestone 7: contract review

**Design record · 5 December 2026**

Milestone 7 of the [Kamotsu design](kamotsu-package-management.md) was given to its implementers as a contract. Before any code was written, Codex Astra reviewed the first draft against the code as an adversary. This record holds the draft, the review as written, and the answer to each finding. The contract the implementers received is the draft with the accepted findings applied.

## Outcome

The review made 25 findings: 9 blockers and 16 majors. Twenty-one are accepted as written. Four are accepted in part, and the part that was not accepted is stated with its reason.

| # | Rule | Finding | Answer |
| --- | --- | --- | --- |
| 1 | A5 | A release from an editable root binds its dependencies' bytes and not the selection, so a different commit with equal linked inputs verifies. | Accepted. The release records an editable-root source mode and the digest of the format 3 lock. Verification in place requires that mode, the same lock digest and agreement with `--expect-source-lock` before it compiles anything. |
| 2 | A3, A4 | Structural checks on the lock admit an altered version, a removed edge or an unreachable entry while every object still matches its pin. | Accepted. The loader regenerates the whole graph from the captured manifests and requires equality with the lock. |
| 3 | A6, C1 | The set of pins an update may move can grow during the search, through a candidate's manifest or a lost route. | Accepted. The set is fixed before the search: the named packages, and the pins a changed declaration of an editable package excludes. |
| 4 | A6, C3 | The preview builds its starting graph with the loader that refuses the drift the preview exists to repair, and a list of names omits a forced release. | Accepted in part. The starting side comes from the starting lock and the old objects. The proposal separates explicit targets, releases forced by a declaration, introduced and dropped names and changes of source kind, and applying recomputes it. **Not accepted:** storing each editable package's source identity, policy and grants in the lock as a review baseline. An editable package is reviewed in the history of its own checkout, and a baseline that later edits do not invalidate would be a second, stale record of it. The proposal lists each editable package's current grants and policy digest instead. |
| 5 | C2 | "Reached only by path-only declarations" lets a range in another package bind a path-only edge again. | Accepted. Any reachable path-only declaration inside a registry package needs a held pin, a root range or `--pin`. |
| 6 | B2 | Field reads, variants through an alias and `mod` do not pass through the function the draft named. | Accepted in part. Every resolution of a name the source writes is recorded, `mod` included, once per occurrence. **Not accepted:** treating the selection of a field or variant on a value as a reference that needs a declaration. The rule exists for the phantom dependency, a name that resolves only because another package links its owner. A field read on a value that arrived through a dependency's API depends on that dependency's public surface, which B3 makes it declare. |
| 7 | B3 | Following only the package's own definitions lets a private dependency's type out through a legacy dependency's alias. | Accepted, with one bound. Every package that owns something in the expanded public surface must be a direct public dependency. Transparent aliases are expanded across package boundaries, because an alias is its target. A nominal item of another package is recorded with its owner and not opened, because its definition is that package's surface. |
| 8 | B3 | An example or an unused import in a spec file changes the sealed interface without any `pub` item naming the dependency, and a public specification function in a proof file can be unfolded. | Accepted. Everything in a spec file is surface, and so is every public item in an implementation or proof file as far as a client can depend on it. |
| 9 | B3 | A private field's refinement reaches callers through well-formedness, and Core has lost the owner of a constant in an array length. | Accepted. All fields count, and the check uses the provenance of resolution before aliases are erased and constants inlined. |
| 10 | A2 | Listing the declarations that name another registry still prints one parent. | Accepted. Every request for the target is listed, the one that matches the index included. |
| 11 | A2 | Resolving the registry part alone picks a release whose module an editable package owns, and the older admissible release is lost. | Accepted. One resolver is seeded with the editable packages as fixed facts. |
| 12 | A3, A4, B1 | A visibility edit could invalidate the lock in one implementation and not in another. | Accepted. A source request is the decoded path, or registry and range. Strictness and visibility are manifest policy and never enter a lock. |
| 13 | A4 | The pinned replacement rule selects dependencies by name, so a replacement can pick up an editable package it did not ask for. | Accepted. Replacements are traversed through their actual declarations. |
| 14 | A4 | A generator input or a path dependency can point at the lock or into the object store. | Accepted. The root's control paths are reserved. |
| 15 | A4 | A fetch run in a nested package pins the wrong root, a format 2 lock beside a manifest hides the manifest, and several commands treat any lock as an immutable root. | Accepted. The consuming root owns the selection, the ambiguous layout is refused, and commands dispatch on the kind of each node. |
| 16 | A5 | Refusing `bundle export` leaves `bundle verify` open to a hand-assembled bundle. | Accepted. Format 3 is rejected at the bundle boundary. |
| 17 | A6, A7 | No stated result for a change of registry or for removing the last registry edge. | Accepted. An update stays in the lock's registry, a switch needs a fresh selection, and an empty pinned set is valid. |
| 18 | C4, C5 | A refused update and an update that changes nothing both leave the versions as they were. | Accepted. A solo update that is blocked is refused and names what blocks it. "Nothing would change" is said only for equal locks. |
| 19 | C1, C3, C5 | A catalog cannot express the registry fixture, and a named target could be dropped silently. | Accepted. `--catalog` is for format 1, every target must be in the result, and the catalog test swaps module ownership. |
| 20 | B3 | A binary has sealed interfaces too. | Accepted. No exemption. |
| 21 | B2 | A stored proof script can name a declaration of a transitive package. | Accepted as a stated limit. Scripts are not examined in this milestone. They are counted and reported as unexamined, never as clean. Checking them needs owner information inside the Lean elaboration. |
| 22 | B5, B6 | A measurement that stops at the first error reports part of the findings, and one that relinks a shared library counts twice. | Accepted. |
| 23 | B1, B6 | Plan digests bind the toolchain build, so they cannot stay equal across a toolchain change. | Accepted. Core, interface digests, inventory and encodings are compared, and the new observations stay out of the cycle check and the interface digest. |
| 24 | A8 | The listed tests pass for an implementation that hashes absolute paths or ignores the lock in approvals. | Accepted. Relocation, a README-only and a mode-only object edit, a forged edge table and an index-digest-only change are tested. |
| 25 | B7 | A discarded copy leaves the Iroha manifests unfixed, and a path-based check qualifies neither format 3 nor any library's exposure. | Accepted in part. The revisions are frozen, enumerated and measured packages are both reported, the edges are delivered as patches against those revisions, and the Norito run is offline with acquisition hidden and no package skipped. **Not accepted:** converting the committed `examples/norito` manifest to registry declarations. The repository's libraries are laid out for path declarations and other flows read that manifest, so the qualification uses a copy of the example with registry declarations. Converting the committed example is the owner's decision. |

The draft's five decisions after the review: the manifest key for strictness (1), updates through preview and apply (4) and the v2 proposal schema (5) stand. Decision 2 now applies to declared references only, and exposure follows expansion. Decision 3 is withdrawn: a release from an editable root binds its lock.

## The review as written

1. **Blocker A5, decision 3.** “The Ofuda records no `sources.lock` digest and no `<name>.sources` sidecar is written, because the root is not an exact source object.” Release `app` with `codec@1.0.0` at commit X. In a second checkout, use a separately authenticated index that selects the same version at commit Y, differing only in a tracked README. Run `verify` on X’s Ofuda and artifact in the second checkout. The linked inventory, Core, obligations and executable agree. The draft permits success under Y, and `--expect-source-lock` cannot establish X because the certificate has no lock field to compare. The root’s editability does not prevent binding its dependency selection. `kotowari/05-toolchain.md:398`, `crates/kamotsu/src/certify.rs:81`, `crates/kamotsu/src/verify.rs:153`, `crates/kamotsu/src/verify.rs:219`.

   **Replacement:** “A format 3 release records a distinct editable-root source mode and the digest of the canonical format 3 lock captured for the build. In-place verification requires that mode, a matching local lock digest and agreement with any `--expect-source-lock` before compilation or proof replay. It then regenerates the inventory, goals and artifact from the editable files and rehashed objects. No portable sidecar is required. Test a different commit with identical linked inputs, a missing lock, and a different index digest with identical pins.”

2. **Blocker A3/A4.** “It requires the dependency declarations of every editable package to equal the edge table the lock records for it.” Let `app → lib`, with `lib` pinned at `1.0.0`. Set `registry.versions.lib` to `1.9.0` under `^1`, or remove `lib → leaf` from the lock while retaining the genuine object, or append an unreachable editable package and an empty edge table. The listed structural checks admit these edits. Rehashing `lib` proves its bytes match its pin. It does not prove that the lock accurately describes those bytes or the rooted graph. Format 2 already checks the selected version against the manifest and compares regenerated edges and reachability. `crates/kamotsu/src/package/graph.rs:249`, `crates/kamotsu/src/sources/lock.rs:145`, `crates/kamotsu/src/sources/lock.rs:208`.

   **Replacement:** “Starting at the editable directory, regenerate the complete reachable graph from the captured manifests. Require exact equality with the lock’s root name, editable-name set, pinned-name set and every package’s outgoing source requests. Validate all names and pins. Each registry edge selects a pin from the named registry at an admitted version, and each pinned manifest declares exactly its selected name and version. Resolve editable paths relative to their declaring manifest and pinned sibling paths in the logical catalog. Check library kind, toolchain, cycles, unique package source and module ownership across the complete graph. Reject missing and extra nodes or edges before compilation. Use the same rehashed buffers for validation, planning, generator replay and compilation.”

3. **Blocker A6/C1.** “It holds every pin that the current declarations still admit, releases exactly the packages a changed or added declaration excludes at their held version plus the named ones.” Start with `app → a@1 → c@1`. Change the editable request for `a` to `^2`. The newly selected `a@2` requires `c ^2`. Calling its manifest edge an “added declaration” lets zero-name `update` move `c` without the operator naming it. A traversal can do the same by dropping the old route to `c` and rediscovering `c` through another parent. Both readings defeat the third-pin guarantee. `docs/design/kamotsu-package-management.md:31`, `kotowari/05-toolchain.md:521`, `crates/kamotsu/src/sources/commands.rs:737`.

   **Replacement:** “Before searching, freeze the releasable set from the starting lock. It consists of explicitly named pinned packages and starting pins directly excluded by an added or changed source request in the current editable closure. Candidate manifests, search order, temporary loss of reachability and `--pin` cannot enlarge that set. For every starting name reached in the final graph outside that set, preserve its registry, version, origin, commit and tracked-tree digest, including a held yank. Drop a pin only when absent from the final graph. If a candidate requires another held pin to move, identify the pin and the blocking declaration so the operator can name it.”

4. **Blocker A6/C3.** “The proposal lists each declaration change (manifest, old, new) and its digest covers them.” Change `app → helper` from `../old` to `../new`, delete `../old`, and give the new `helper` the same name but different grants and a new registry dependency. Today preview constructs the *before* graph with `old.graph()`. A4 would reject the drift that A6 exists to repair. Reading `../new` for both sides instead makes the grant change disappear. A sorted list of command-line names also omits an automatically released pin whose final version happened to stay put. The existing install guard compares only the source lock. `crates/kamotsu/src/sources/commands.rs:43`, `crates/kamotsu/src/sources/commands.rs:635`, `crates/kamotsu/src/sources/commands.rs:699`, `crates/kamotsu/src/sources/commands.rs:782`.

   **Replacement:** “Construct the historical side from the starting lock and authenticated old objects. Record the editable source identity, effective policy and grants used as the baseline when writing a format 3 lock. These are review baselines and do not freeze subsequent editable source edits. Preview works after an old editable path disappears. Human output and the canonical v2 record distinguish explicit targets, declaration-forced releases with their causes, introduced and dropped names, source-kind transitions, and old and proposed declarations, sources, pins, policies and grants. Retain R17’s notices, continuity coverage, operator pins, bypasses and downgrades. Hash the complete record using logical manifest locations. Apply recomputes it from freshly captured inputs and checks the starting lock and editable selection inputs before installation. A stale review leaves the lock untouched.”

5. **Blocker C2.** “A target that is reached only by path-only declarations and has no root range needs its own `--pin`.” The word “only” reopens the first blocker from round two. Root `app` declares `a` and `b`. Registry package `a` declares `leaf = { path = "../leaf" }`, and `b` declares `leaf` with `^2`. On `update leaf b --index NEXT --preview`, `leaf` has a ranged incoming edge. It still has no binding reviewed by the root for `a`’s path. The existing solver tests whether **any** path edge exists. `docs/design/2026-12-04-kamotsu-round2-review.md:51`, `kotowari/05-toolchain.md:500`, `crates/kamotsu/src/sources/registry.rs:569`.

   **Replacement:** “In a registry resolution, every target of a reachable path-only declaration inside a registry package needs a still-held pin, a registry range for that target in the actual root manifest, or an exact operator pin. Explicit and declaration-forced release both remove the held binding. A transitive range, a range in a second editable package, and the number of eligible releases cannot supply it. An unbound path refuses resolution even when backtracking could hide it. Exact-catalog updates use their exact catalog pins.”

6. **Blocker B2.** “Every resolved cross-module reference passes through `Env::check_access`.” Let strict `a` declare `b`, let `b` declare `c`, and let `b::make()` return `c::S`. In `a`, `let x = b::make(); x.n` explicitly selects `c::S.n`. Executable, specification and constant field lookup all have paths outside `check_access`. `use b::Alias; Alias::V` can similarly resolve the alias in B and the variant in C. A binary can write just `mod c;` and name C without resolving an item at all. `crates/makoto-front/src/exec.rs:652`, `crates/makoto-front/src/spec.rs:653`, `crates/makoto-front/src/consts.rs:773`, `crates/makoto-front/src/patterns.rs:75`, `crates/makoto-front/src/load.rs:189`, `kotowari/05-toolchain.md:345`.

   **Replacement:** “For each successful source-written module, import, item or member resolution, record its source span and defining package. Include explicit `mod`, field reads, writes and initializers, variant construction and patterns through aliases, examples, and named proof hints. Use the resolved receiver or enum type to identify a member’s owner. Passive passage of an inferred value, built-ins and compiler-injected module declarations create no direct-reference obligation. Count an occurrence once across type probes and repeated linking.”

7. **Blocker B3, decision 2.** “It does not follow into Q: Q's own check covers Q.” Strict P declares Q public and R private. Legacy Q declares R private and exports `pub type Wire = r::Token;`. P exports `pub type Packet = q::Wire;`. `check` can accept both packages as written. P’s client receives exactly the R type P marked private. Checking only owners of names written in P misses it. Checking only lowered types loses the intermediate alias and its ownership. `crates/makoto-front/src/types.rs:73`, `docs/design/kamotsu-package-management.md:180`.

   **Replacement:** “Decision 2’s source-written rule applies to B2. For B3, follow the selected definitions across package boundaries and retain the owner at each expansion step. A strict package must publicly declare every foreign owner whose type, constant or predicate appears in its expanded public declaration. Validate the public edges used by that expansion, including those in a legacy dependency, and report the first private or missing edge and the expansion route. Limit the check of a legacy dependency to definitions contributing to the strict package’s surface.”

8. **Blocker B3.** “Function bodies, private items and proof bodies are not part of the surface.” Put `example f() == q::ANSWER;` in `p.spec.mkt`, with P’s edge to Q private. No `pub` item need mention Q. Nevertheless, the example changes a sealed proof obligation, and its reference changes P’s interface digest. Even an unused `use` of a Q spec item enters that digest. Conversely, a public `spec fn` in `p.proof.mkt` can be named and unfolded by a client proof. The spec-file restriction governs what a **spec-file caller** may name. `kotowari/02-specification.md:475`, `kotowari/02-specification.md:482`, `kotowari/02-specification.md:499`, `kotowari/01-language.md:734`, `crates/makoto-front/src/env.rs:495`, `crates/makoto-front/src/proof.rs:24`.

   **Replacement:** “Include every foreign dependency contributing to a sealed `.spec.mkt` interface, including imports, private helpers and examples with their callees, ghost and ordinary arguments, before/after referents and expected outcomes. Also include declarations accessible to clients in each permitted file role, including unfoldable specification functions in implementation and proof files and the statements of public lemmas and axioms. Follow private definitions contributing to those surfaces. Ordinary executable bodies, lemma proof steps and implementation-only examples receive B2 checking and create no exposure solely by occurring there.”

9. **Blocker B3.** “The `pub` fields, variants, alias targets, refinement bases and predicates of `pub` types.” P exports `pub struct S { hidden: q::Refined }` and a public lemma taking `S`. A caller must establish well-formedness of **every** field, including `hidden`. Changing Q’s predicate changes the caller’s obligation. A second failure goes the other way: scanning only Core loses the owner of `q::N` in an array length and of `q::ANSWER` in a folded public constant. `kotowari/04-verification.md:187`, `kotowari/04-verification.md:199`, `kotowari/02-specification.md:372`, `crates/makoto-front/src/types.rs:49`, `crates/makoto-front/src/spec.rs:703`.

   **Replacement:** “Check the resolved source provenance and the elaborated client obligation. Include complete parameter and result types, ghost and reference modes, entry and final mutable referents, aggregate well-formedness through private components, array lengths, refinement predicates, and constant initializers before evaluation. Include `requires`, `ensures`, `decreases`, unfoldable definitions and each callable’s declared effects. Built-in effects such as `io` have no package owner. A private implementation callee used to perform a declared effect creates no exposure by that fact alone.”

10. **Major A2.** “Otherwise the refusal lists every declaration that names another registry with its manifest location and route (R6: both parents, not one).” With index `home`, let `app → left → leaf` request `home/^1` and `app → right → leaf` request `away/^1`. Listing every declaration that names *another* registry prints only `right`. That is the outstanding milestone 6 defect. It also occurs in a format 2 pinned root. `docs/design/2026-12-04-kamotsu-round2-review.md:33`, `crates/kamotsu/src/sources/registry.rs:357`.

   **Replacement:** “For a registry conflict, report every conflicting request for the target, including the request matching the supplied index. Give each declaring package, manifest field and location, registry, range and root-to-declarer route. Apply this rule to format 2 and format 3 fetches and updates. A wrong registry in a fixed editable declaration is a refusal. A wrong registry in an authenticated candidate is a reported branch rejection under R8. Test both parent orders, with one parent matching the supplied index.”

11. **Major A2.** “The rules of milestone 6 apply unchanged.” The solver currently starts with one registry-selected root. Suppose editable `helper` owns module `wire`, registry `codec@2` also owns `wire`, and `codec@1` owns only `codec`. Solving the registry portion in isolation picks `codec@2`. Discovering the collision after selection and refusing loses the valid `codec@1` solution. The same case exists for a module owned by an editable binary root. `crates/kamotsu/src/sources/registry.rs:171`, `crates/kamotsu/src/sources/registry.rs:551`, `kotowari/05-toolchain.md:513`.

   **Replacement:** “Seed one resolver with all fixed editable packages, their owned modules including binary source modules, and their registry requests with the original parents and routes. Test authenticated candidates against those fixed facts during search. An authenticated module collision can select an older admissible candidate with a reported bypass. An unavailable candidate stops the search and failed authentication aborts it. Exercise all three outcomes against the same mixed graph.”

12. **Major A3/A4/B1.** “It requires the dependency declarations of every editable package to equal the edge table the lock records for it.” B1 leaves `visibility` outside `DependencyRequest`. Change just `helper → codec` from private to public. One implementation accepts the unchanged lock and immediately changes enforcement. Another demands `update`, although the proposed format has no value it can change. The same ambiguity applies to comments and TOML layout under “recorded verbatim.” `crates/kamotsu/src/package/graph.rs:82`, `crates/kamotsu/src/package/graph.rs:142`, `crates/kamotsu/src/package/plan.rs:34`.

   **Replacement:** “For A3, A4 and A6, a source request consists of the dependency name and either the decoded path string or the decoded registry and range strings. Compare those values exactly, independently of TOML layout. Strictness and visibility are manifest policy. Changing either takes effect on the next check and changes the manifest-bound plan and approval digests. A policy-only edit neither invalidates the source lock nor authorizes a zero-name update. Test these changes in a non-root editable package.”

13. **Major A4.** “Every surviving dependency is an editable package, a pin the lock holds, or another replacement.” Suppose `app` has editable `e@1` and pinned `p`. `p′` declares `e` from registry `away` at `^1`. `check --replace p=../p-fix` can satisfy the quoted rule by selecting the existing editable E by name. The pinned replacement implementation looks up names and then checks versions. It would also silently substitute the original editable E for a declaration pointing at a different directory containing E. `crates/kamotsu/src/package/replace.rs:273`, `crates/kamotsu/src/package/replace.rs:309`, `crates/kamotsu/src/package/replace.rs:323`.

   **Replacement:** “Apply all replacements together and traverse their actual declarations. An explicitly replaced name selects that replacement on every incoming edge and must satisfy every incoming range. Otherwise a registry request must match the locked registry, name and range. A path selecting an editable member must resolve to that member’s captured directory. A path selecting a locked registry sibling uses its logical sibling identity. Refuse an unselected dependency or source mismatch with the declaring field. Preserve R10’s pruning, unused-replacement refusal, distinct approval identity and release and lock-write restrictions.”

14. **Major A4.** “`objects/` and `Kamotsu.sources.lock` in the package directory are not package sources.” An editable manifest can declare `inputs = ["Kamotsu.sources.lock"]` for a generator or point a path dependency at `objects/<old-tree>`. The generator path grammar admits the first, and planning explicitly hashes auxiliary files absent from the snapshot. The second treats a cached object as editable bytes and bypasses the pin check for that source. `crates/ofuda/src/manifest/generator.rs:24`, `crates/kamotsu/src/package/graph.rs:54`, `crates/kamotsu/src/package/plan.rs:46`.

   **Replacement:** “Reserve the format 3 root’s actual control file and object-store subtree. Refuse an editable dependency directory, replacement, generator tool or generator input that resolves into those control paths, including through a directory alias. Require an ordinary store directory before acquisition. Apply the reservation to this root’s control paths only. Existing ordinary packages and files tracked inside authenticated objects retain their existing interpretation.”

15. **Major A4.** “An editable manifest with a registry declaration and no lock gets a diagnostic that names the `fetch --index FILE --expect-index DIGEST` to run in that directory.” For `app → helper` by path, with the registry request in `helper`, running fetch in `helper` creates the wrong root’s selection. Conversely, installing a valid format 2 lock beside `app/Kamotsu.toml` currently makes discovery ignore the editable manifest entirely. Other code equates *any* lock with an immutable root: plain `generate` refuses, `prove` skips the root’s own stale script headers, and `why` indexes the pin map even for an editable node. `crates/kamotsu/src/package/graph.rs:218`, `crates/kamotsu/src/generator/mod.rs:132`, `crates/kamotsu/src/package/local.rs:43`, `crates/kamotsu/src/commands/prove.rs:229`, `crates/kamotsu/src/commands/plan.rs:877`.

   **Replacement:** “The consuming root owns the selection. Diagnostics name the offending manifest and give the fetch or update command for the consuming root. A nested package’s source lock cannot supply that selection. Require a matching editable manifest for format 3 and diagnose an ambiguous co-located format 1 or 2 control root. Dispatch on root and node source kinds. `plan` and `why` identify editable nodes without a Git pin. The editable root retains `generate`, `generate --inputs-digest` and its own `prove` script refresh behavior. Dependencies and stored objects remain read-only. All graph-loading entry points, including indexed audit, lint, explain and proof coverage, use the same selection checks.”

16. **Major A5.** “`bundle export` is refused for a format 3 lock.” An author can assemble a directory manually and run `bundle verify DIR`. If its format 3 lock is accepted by the common loader, an editable edge such as `../helper` can obtain source outside the purportedly self-contained bundle. Refusing the writer leaves the reader exposed. `crates/kamotsu/src/sources/bundle.rs:25`, `crates/kamotsu/src/sources/bundle.rs:61`, `crates/kamotsu/src/sources/bundle.rs:133`.

   **Replacement:** “Portable bundle export, bundle verification and pinned-release sidecar loading accept only fully pinned lock formats. Reject format 3 at the bundle boundary before opening any editable path. Test a hand-assembled bundle with a valid external editable dependency as well as a refused export.”

17. **Major A6/A7.** “After a dependency declaration of an editable package changes, `fetch` over the format 3 lock refuses and names `update`.” Change the sole registry from `alpha` to `beta`. Updating against `alpha` cannot satisfy the declaration. Updating against `beta` must fail registry continuity. There is also no stated result for removing the last registry edge or for a first fetch in a wholly path-only graph. `crates/kamotsu/src/sources/commands.rs:137`, `crates/kamotsu/src/sources/commands.rs:185`, `docs/design/kamotsu-package-management.md:158`.

   **Replacement:** “An ordinary update stays within the starting lock’s registry and applies R9 to all starting pins, including pins about to be removed. A registry switch requires a separately authenticated fresh selection in a fresh checkout. Diagnose that case explicitly. Initial format 3 fetch requires a reachable registry request. Reviewed removal of the last registry edge produces a valid empty pinned set under the original registry. Report editable-to-pinned and pinned-to-editable transitions explicitly.”

18. **Major C1/C4/C5.** “`update a` alone and `update b` alone each leave both versions as they were and report the bypass.” A failed preview and a successful no-op proposal both leave versions unchanged. The existing regression requires failure when retrying the starting target would conceal a held dependency blocking the upgrade. Conversely, if `a@1`’s `b ^1` constraint is already known, `b@2` is filtered before candidate evaluation and has **no bypass entry**. A new index can also change the lock digest while every selected version stays put. `crates/kamotsu/src/sources/registry.rs:636`, `crates/kamotsu/src/sources/registry.rs:655`, `crates/kamotsu/src/sources/registry/tests.rs:241`.

   **Replacement:** “For the two-package fixture, each solo preview refuses, identifies the attempted upgrade and the blocking held package or range, emits no applicable proposal, and preserves the lock. Distinguish range exclusion from an authenticated candidate bypass. Preserve the existing admissible intermediate-upgrade behavior. The joint preview succeeds and moves both targets. Report partial target movement individually. Say ‘nothing would change’ only for equal canonical locks. A snapshot-only change shows both index digests.”

19. **Major C1/C3/C5.** “With `--catalog`, each named package takes the catalog's pin, every other package keeps its pin, and newly required packages come from the catalog.” A catalog cannot express the registry range fixture in C5, and accepting a catalog for a registry lock would bypass registry continuity. The draft also leaves room to ignore a named target pruned by another target’s update or to let a name itself create reachability. `crates/kamotsu/src/sources/commands.rs:164`, `crates/kamotsu/src/sources/commands.rs:688`, `crates/kamotsu/src/sources/registry.rs:180`.

   **Replacement:** “Use `--catalog` for format 1 and `--index` for formats 2 and 3. Every explicit target must be a distinct starting pin reached in the proposed graph. Names and operator pins constrain selection and never introduce an edge. Accept zero names only for A6 source-request drift. Use the sorted target set for search and for the proposal digest. For the exact-catalog joint test, let `a@1,b@1` own modules `m,n` and `a@2,b@2` own `n,m`. Each solo replacement collides and the pair succeeds. Assert the third package’s complete pin, refusal of an unused or repeated target, and rejection of a v1 proposal digest.”

20. **Major B3.** “A binary has no clients and is exempt from B3.” A strict binary can have sibling `service` and `client` modules, with `service` exporting a sealed `pub fn accept(x: q::Token)` through a private Q edge. Its Ofuda records that interface. R14 says “public declaration” and contains no binary exception. Inferring an exemption from the presence of `main` would also exempt libraries compiled with the synthetic entry point. `docs/design/kamotsu-package-management.md:28`, `kotowari/01-language.md:710`, `crates/kamotsu/src/package/local.rs:113`, `crates/kamotsu/src/package.rs:281`.

   **Replacement:** “Apply B3 to public declarations and sealed interfaces owned by every strict package, including modules of a binary. Determine ownership from the selected package manifests. A private dependency used solely by an ordinary executable body remains permissible. Test a strict binary’s own public declaration and a strict library linked through a legacy binary.”

21. **Major B2.** “In a strict package P, every reference in P's `.mkt` sources (implementation, spec and proof files) that resolves to an item of a module owned by another package Q requires Q to be named in P's `[dependencies]`.” Stored `.proof` scripts are another package-authored reference path. A script owned by A can explicitly unfold a generated definition belonging to transitive C. Real scripts already use these names, and their elaboration wrapper imports the linked definitions. A front-end-only measurement can therefore claim clean while missing a direct dependency of the proof. `examples/divrem/proofs/divrem/rem.proof:18`, `crates/saniwa/src/driver.rs:392`, `crates/makoto-front/src/lib.rs:125`.

   **Replacement:** “Cover explicit references from package-owned stored proof scripts to generated Makoto declarations. Attribute the script to the package owning its obligation and check resolved declaration owners during script elaboration. Compiler-generated mentions required to express the goal do not create source references. Report script coverage separately in measurement; an unexamined script cannot count as checked.”

22. **Major B5/B6.** “Violations are reported for every package whose front end completes, even when the check then stops for another reason.” Put violations in two independently compilable sibling libraries. Returning the first strict error stops the topological loop, so the second front end never “completes.” The contract permits a partial report. Conversely, repeatedly compiling a shared library can inflate a count. The current module-pair map retains one span, and the linked module set contains transitive modules. Neither supplies the required ownership and occurrence information. `crates/kamotsu/src/package/local.rs:26`, `crates/kamotsu/src/package/local.rs:55`, `crates/makoto-front/src/env.rs:513`, `crates/kamotsu/src/commands/check.rs:7`.

   **Replacement:** “Validate actual manifest syntax first. Measurement uses the same B2/B3 predicates, ownership map, default visibility and exposure traversal as manifest enforcement with all packages opted in. Collect findings without stopping at the first R14 violation. Visit every independently checkable package and identify each blocked package and reason. Group by rule, referring package and module, and target package. Count distinct source occurrences, select the first by logical path and span, and sort identically in human and JSON output. Report coverage and ordinary check failures separately. Test mixed strictness, a shared diamond, two failing siblings and a later proof failure. Complete measurements and equivalent all-strict runs must agree on findings.”

23. **Major B1/B6.** “A package without the key compiles exactly as before: same diagnostics, same Core, same plan and approval digests.” A real milestone 7 build necessarily has a different `toolchain.build`. Kamotsu hashes every crate’s sources and binds that identity into the plan, approval and Ofuda. Freezing the old identity to meet this sentence would invalidate R11. There is also a preventable compatibility break: routing new observations through `check_access` can change legacy module-cycle edges and sealed interface digests. For example, a legacy projection `b::ORIGIN.x` can gain a new direct interface-digest input for the package defining `x`. `crates/kamotsu/build.rs:38`, `crates/kamotsu/src/package/plan.rs:438`, `crates/kamotsu/src/certify.rs:88`, `crates/makoto-front/src/env.rs:513`, `crates/makoto-front/src/lib.rs:495`.

   **Replacement:** “For an unchanged graph with no opt-ins, preserve diagnostics, Core and legacy encodings. Keep R14 observations separate from existing cycle and interface-digest inputs. At fixed toolchain, external measurements and evidence, compare source-plan and approval digests, proof-lock and Ofuda bytes against legacy fixtures. Compare canonical format 1 and 2 source-lock bytes and digests directly across implementations. Production approvals and certificates continue to bind the actual compiler build. A legacy parent honors enforcement in an opted-in dependency.”

24. **Major A8.** “A source edit changes the plan digest with no fetch … release and in-place `verify` round trip … an object edited in `objects/` is detected at load.” These tests pass if the implementation hashes absolute editable paths, ignores the source lock in approvals, checks drift only in the root, or verifies any selection with the same linked inventory. Editing one `.mkt` object also cannot distinguish full tracked-tree verification from hashing only compiler inputs. `crates/kamotsu/src/package/plan.rs:187`, `crates/kamotsu/src/sources/objects.rs:142`, `crates/kamotsu/src/commands/plan.rs:453`.

   **Replacement:** “Relocate the whole root, its second editable package and its store. Hide the index and acquisition checkouts. Require equal source-plan and approval digests and working human and JSON `why` for the root, the editable library and a pin. Edit only the second editable manifest and exercise stale loading, fetch, preview and apply. Change only a tracked README or executable bit in an object and require refusal. Change only the canonical lock’s index digest and require a different plan, rejection of the old approval and rejection of the old release in place. Exercise a forged pinned edge table and an unreachable lock entry.”

25. **Major B7.** “Add the missing direct edges to the copied manifests … Run a full `check` with `strict_dependencies = true` on a proof-qualified root with dependencies.” A discarded copy leaves the owning Iroha manifests unfixed. A path-based check of the current Norito example, with only its binary opted in, can pass without qualifying format 3 or checking any library’s exposure. The example currently declares only a path to `norito` and directly names `sha256`. The recorded Iroha graph has also changed size, and its six known `U0006` failures make a zero exit the wrong measure of Iroha coverage. `examples/norito/Kamotsu.toml:22`, `examples/norito/src/main.mkt:16`, `docs/design/kamotsu-package-management.md:251`, `docs/design/kamotsu-package-management.md:257`, `docs/design/kamotsu-package-management.md:328`.

   **Replacement:** “Identify the exact Iroha root and library revisions. Report the independently enumerated packages, measured packages, findings and coverage before and after the fixes. Deliver the missing edges in the owning manifests or as applicable patches against those revisions. Record exposure findings and independent proof failures separately. Qualify the actual editable `examples/norito` with real registry declarations, a reviewed index digest, the R7 bindings and a format 3 lock. With acquisition checkouts hidden, require a full successful offline `check` with both rules enforced across the selected graph. Missing prerequisites or skipped packages do not pass qualification.”

Examined without separate fault: A1, B4, decisions 1, 4 and 5.


## The draft that was reviewed

Milestone 7 of `docs/design/kamotsu-package-management.md` (revision 3): editable roots with
registry dependencies, direct references and edge visibility (R14), updates of several named
packages, and the two-registry conflict that names only one parent (R6).

Base: branch `kamotsu/design-and-milestones-5-6` at `631c720`.

Acceptance row in the design:

> `examples/norito` consumes locked registry libraries through real registry declarations
> without being published. Strict-reference diagnostics are measured on Iroha and its manifests
> gain the missing edges. A full `check` with enforcement on is required of a proof-qualified
> root. A private dependency's type in a public signature is refused. Two packages that each
> fail to update alone update together, and a third pin is preserved.

#### Part A. Editable roots with registry dependencies

Today the editable loader rejects a registry declaration (`DependencyRequest::path`,
`crates/kamotsu/src/package/graph.rs`) and the first `fetch` refuses a directory that holds a
`Kamotsu.toml` (`fetch_pins`, `crates/kamotsu/src/sources/commands.rs`). A pinned root is a
separate control directory in which the root itself is a pinned Git object.

A1. **Two closures.** The *editable closure* of a root is the root and every package reached
from it through path declarations of editable packages. Each is read from its directory, as
today. The *registry closure* is every package selected from the index for a registry
declaration of an editable package, with its transitive dependencies (registry declarations,
and sibling path declarations inside registry packages, exactly as in a pinned registry root).
A package name that is in both closures is refused, naming both declarations and both routes
(R6). `--replace` remains the way to use a local copy of a registry package.

A2. **First fetch.** `kamotsu fetch --index FILE --expect-index DIGEST [--pin NAME=VERSION]…
[--online]` in a directory that holds an editable `Kamotsu.toml` and no source lock resolves
every registry declaration of the editable closure in one selection and writes
`Kamotsu.sources.lock` (format 3) and `objects/` in that directory. `--root` and `--version`
are refused there: the root is the package in the directory. The rules of milestone 6 apply
unchanged: R7 (a path-only declaration *inside the registry closure* needs a reviewed binding;
"the root manifest" is the manifest of the root package, not of every editable package), R8
(unavailable stops, unauthenticated aborts, authenticated-inadmissible is bypassed and
reported), and `--pin`. Every registry declaration in one root must name the registry of the
supplied index; otherwise the refusal lists every declaration that names another registry with
its manifest location and route (R6: both parents, not one).

A3. **Lock format 3.** Canonical TOML, same writer discipline as formats 1 and 2:

```toml
format = 3
root = "norito_example"
editable = ["norito_example"]          # sorted; always contains the root

[packages.norito]                       # one pin per registry-closure package
[edges.norito_example]                  # one table per package, editable ones included,
norito = { registry = "example", version = "^0.1" }   # recorded verbatim
[registry]                              # name, index_digest, versions; no root_requirement
```

Validation: `editable` is non-empty, sorted, unique and contains `root`; `packages` and
`editable` are disjoint; the edge tables are exactly `packages ∪ editable`;
`registry.versions` has exactly the keys of `packages`; every registry edge is satisfied by the
selected version; a path edge of an editable package targets an editable package and a path
edge of a registry package targets a registry package. Formats 1 and 2 are untouched: every
existing lock parses and re-serializes to the same bytes, and their digests do not change.

A4. **Loading.** Every command that loads a package (`plan`, `why`, `check`, `build`, `test`,
`run`, `prove`, `build --release`, `verify` run in the package directory, `generate --check`,
`audit`) in a directory with a format 3 lock reads the editable closure from its directories
and the registry closure from the object store, rehashed against the pins. It requires the
dependency declarations of every editable package to equal the edge table the lock records for
it. A difference stops the command before any compilation, names the manifest and each added,
removed or changed declaration, and gives the remedy (A6). Loading never resolves and never
uses the network.
- An editable manifest with a registry declaration and no lock gets a diagnostic that names the
  `fetch --index FILE --expect-index DIGEST` to run in that directory.
- Editing a source file of an editable package needs no fetch, changes the plan digest, and is
  what the next command compiles.
- The source plan digest is equal for two checkouts at different paths with equal bytes and an
  equal lock, and differs when the lock differs.
- `--replace NAME=PATH` in a format 3 root follows the pinned-root rule of milestone 5: every
  surviving dependency is an editable package, a pin the lock holds, or another replacement.
  Nothing is acquired.
- `objects/` and `Kamotsu.sources.lock` in the package directory are not package sources: the
  snapshot, inventory and tree digest of the root do not include them.

A5. **Release.** `build --release` in a format 3 root behaves as in an editable root with path
libraries: the Ofuda's inventory covers every linked byte, including dependency manifests and
policies, and `verify` run in the package directory reloads through the lock and the object
store. The Ofuda records no `sources.lock` digest and no `<name>.sources` sidecar is written,
because the root is not an exact source object. `bundle export` is refused for a format 3 lock
and says that publication freezes the root (milestone 10). Stated limit: such a release binds
the bytes of its dependencies and not their origins.

A6. **Changing declarations.** After a dependency declaration of an editable package changes,
`fetch` over the format 3 lock refuses and names `update`. `kamotsu update [NAME…] --index FILE
… --preview` re-resolves with the current declarations: it holds every pin that the current
declarations still admit, releases exactly the packages a changed or added declaration excludes
at their held version plus the named ones, adds newly required packages under R7 and R8, and
drops packages that are no longer reachable. Zero names are allowed only when a declaration
changed. The proposal lists each declaration change (manifest, old, new) and its digest covers
them. `--apply DIGEST` writes the lock under the existing compare-and-swap. `fetch` with
unchanged declarations replays the lock and acquires missing objects, as today.

A7. **Updates in a format 3 root.** `update NAME… --index NEXT [--expect-index D]
[--previous-index OLD] [--pin …] --preview | --apply DIGEST` works as in a pinned registry
root. Naming an editable package is refused: nothing selects it from the registry.

A8. **Tests** (integration, offline, local Git fixtures as in `tests/source_updates.rs`):
first fetch beside an editable manifest; lock bytes canonical and stable across both index
orders; `plan`, `why NAME`, `check` on the result; a source edit changes the plan digest with
no fetch; a declaration edit is refused by every loading command and by `fetch`, previewed and
applied by `update`; a name in both closures refused with both declarations; a declaration
naming another registry refused with every such declaration listed; an editable library
reached by path that itself has a registry declaration; `--replace` of a registry-selected
package; release and in-place `verify` round trip; `bundle export` refused; formats 1 and 2
byte-stable; an object edited in `objects/` is detected at load.

#### Part C. Updates of several named packages

C1. `kamotsu update A B … (--catalog FILE | --index FILE …) --preview | --apply DIGEST` takes
one or more distinct package names. A repeated name is a usage error. All named pins are
released together and every other reachable locked release is held, yanked ones included. With
`--catalog`, each named package takes the catalog's pin, every other package keeps its pin, and
newly required packages come from the catalog.

C2. R7 is unchanged and applies to each target: a target that is reached only by path-only
declarations and has no root range needs its own `--pin`.

C3. The proposal record carries `packages` (sorted) in place of `package`, and its schema tag
becomes `makoto.source-update.v2`. The proposal digest does not depend on the order in which
the names were written. A proposal reviewed under v1 no longer applies; this is stated in the
reference.

C4. When a named target keeps its held version although the index holds a newer eligible
release, the preview says so and gives the reason from the bypass list, in the human output
and in the record. A preview whose proposed lock equals the starting lock says that nothing
would change.

C5. **Tests**, each in both index record orders: `a@2` requires `b ^2` and `b@2` is not
admitted by `a@1`, so `update a` alone and `update b` alone each leave both versions as they
were and report the bypass, while `update a b` moves both; a third package `c` with a newer
release stays at its held version; the digest is the same for `update a b` and `update b a`;
the same joint update through `--catalog`; apply by digest; a stale starting lock is refused.

#### Part B. Declared references and edge visibility (R14)

Today each library is compiled against the union of the closures of its dependencies
(`compile_graph`, `crates/kamotsu/src/package/local.rs`), and the front end receives one flat
list of linked modules, so any module of any transitive dependency is nameable. Every resolved
cross-module reference passes through `Env::check_access`
(`crates/makoto-front/src/env.rs`), which already records one span per module pair.

B1. **Opt-in.** `[package] strict_dependencies = true` turns both rules on for that package.
The default is `false`, and a package without the key compiles exactly as before: same
diagnostics, same Core, same plan and approval digests. A dependency table accepts
`visibility = "public"` or `"private"` (default private) beside `path` or beside `registry`
and `version`. `visibility` in a manifest that is not strict is an error, because a key that
does nothing is the unused-patch problem. The serialized forms of `DependencyRequest` and
`RegistryDependency` do not change, so no source lock changes. Visibility is covered by the
manifest's bytes and is displayed by `plan` outside the plan digest.

B2. **Declared references.** In a strict package P, every reference in P's `.mkt` sources
(implementation, spec and proof files) that resolves to an item of a module owned by another
package Q requires Q to be named in P's `[dependencies]`. The rule looks at what the name
resolves to, so `use m::x;`, a qualified `m::x`, a type, a pattern, a variant and a struct
literal are all covered, and an import cannot be avoided by writing the qualified name. The
diagnostic has its own code, points at the reference, names the item, the owning package Q, the
manifest of P that should declare Q, and the route through which Q is linked today.

B3. **Exposure.** In a strict library P, an item owned by another package Q may appear in P's
public surface only when P's declaration of Q says `visibility = "public"`. The public surface
is what a module of another package can depend on: the signatures, contracts and effects of
`pub` functions; the signatures of `pub` specification functions, and their bodies where a
client can unfold them; the statements of `pub` lemmas and axioms; the `pub` fields, variants,
alias targets, refinement bases and predicates of `pub` types; the types and values of `pub`
constants. The check follows P's own aliases and P's own client-visible definitions
transitively, so a private alias of P that stands for Q's type in a public signature is
caught. It does not follow into Q: Q's own check covers Q. Function bodies, private items and
proof bodies are not part of the surface. A binary has no clients and is exempt from B3. The
diagnostic names the public declaration, the foreign item, Q, and the edge to mark public.

B4. **Where it is enforced.** A violation in a strict package is an error wherever that
package is compiled: as the root or as a dependency, editable, pinned or selected from a
registry, in `check`, `build`, `test`, `run`, `prove`, a release and `verify`.

B5. **Measuring.** `kamotsu check --strict-dependencies` applies both rules to every package of
the root's graph whether or not it opted in, reports every violation (one line per referring
module and target package, with the first reference and a count), and exits 1 when there is
any. Violations are reported for every package whose front end completes, even when the check
then stops for another reason. JSON records: `undeclared-reference`, `private-exposure`.

B6. **Tests.** A → B → C: A names C through `use` and through a qualified path; refused when
A is strict, accepted once A declares C, accepted unchanged when A is not strict. B exposes
C's type in a `pub` signature, through a private alias of B, in a `pub` constant's value and
in an unfoldable `pub` specification function: each refused while B → C is private and
accepted when it is public. C's type in a private function or in a body is accepted.
`visibility` without `strict_dependencies`, and an unknown value, are manifest errors. The
existing fixtures keep their plan digests.

B7. **Qualification.** Run `check --strict-dependencies` on a copy of the Iroha root and its
libraries, list the violations per package, add the missing direct edges to the copied
manifests (plain path declarations, which the published toolchain already accepts), and show
zero undeclared references afterwards. List the exposure findings and the edges that would
have to be public. Run a full `check` with `strict_dependencies = true` on a proof-qualified
root with dependencies (the Norito example over `norito`, `sha2` and `simdutf8`).

#### Decisions this contract makes where the design is silent

1. Strictness is a manifest key (`[package] strict_dependencies`), not an edition.
2. A reference is what the source wrote, resolved. A type that only flows through a
   dependency's API, or an alias of a dependency that expands to a third package's type, is
   not a reference by the consumer. The chain of public edges covers it, provided every
   package on the chain is strict.
3. A format 3 release is a development release: bytes bound, origins not.
4. A changed declaration goes through `update --preview` and `--apply`, never through `fetch`.
5. The proposal schema moves to v2 for every update, single-name ones included.
