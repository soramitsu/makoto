# Kamotsu milestone 8: contract review

**Design record · 5 December 2026**

Milestone 8 of the [Kamotsu design](kamotsu-package-management.md) delivers `compat`, `test --bounds` and compatibility labels in the update preview (rule R15). It was given to its implementers as a contract. The first draft was written by Codex Astra from the code alone. The manager added the delivery plan and several decisions, and two reviewers then read that second draft against the code as adversaries, separately: Codex Astra and Claude Opus. This record holds the contract the implementers received, both reviews as written, and the answer to each finding. It also holds the corrections found while building, and the findings of the adversarial review each delivered package received from the model that did not write it.

## Outcome

The first review made 15 findings: 5 blockers and 10 majors. Ten are accepted and five are accepted in part. The second review made 17 findings: 2 blockers, 11 majors and 4 minors. Fourteen are accepted and three are accepted in part. Wherever a part was not accepted, it is stated with its reason. The answers became section 11 of the contract.

The two reviews overlap little. The first concentrated on what a client can observe that the draft did not compare. The second concentrated on what the four implementers would build differently from the same text.

### First review

| # | Section | Finding | Answer |
| --- | --- | --- | --- |
| 1 | 3, 9 | A stronger guarantee is certified `compatible`, and a client's own example that named an outcome the old contract admitted becomes false. | Accepted in part. The claim is now stated: contracts bound behaviour from above, and the sealed examples a release ships are its only commitments from below. `compatible` excepts a client's own `example` that names a function of the subject, and the certificate lists as `narrowed` every function whose old and new guarantees were not proved equivalent. **Not accepted:** requiring equivalence for `compatible`. Every strengthened guarantee would then be a breaking change, against the three implications of the approved design. This is a judgment about what a version promises, and it is the owner's to revisit. |
| 2 | 3 to 5, 10 | A goal binder holds a logical carrier, so a refutation cannot be decoded by source type, and a replay could resolve a new-side call through old-side tables. | Accepted. One comparison object owns the merged program, the obligations, and for each binder its source type, side, role and guards. Bases and unfolding tables come from that same program. Only a public preservation rule can decide a semantic break. |
| 3 | 2, 3 | An exported type that no function uses can change its set of values through a private refinement. | Accepted. Every publicly nameable or publicly reachable type whose closure differs needs a proof that the two sides admit the same values, each computed in its own definitions. |
| 4 | 2 | Comparing refinement predicates gives a false green for two separately declared refinements, and a changed base type gives a false red for an array that became a slice. | Accepted in part. Green needs identical source types in every slot. A short list of differences is a definite break, and every other difference is `unknown`. **Not accepted for this milestone:** modelling the loan rules to certify a widening such as `&[T; n]` to `&[T]`. It is `unknown`. |
| 5 | 3, 5 | Two readings of the qualification rule give opposite verdicts for an old side that does not qualify, and the policy helper counts examples no checker accepted. | Accepted in part. Qualification is restated per verdict, provenance is recorded at enumeration, and an unreplayed goal is never counted. **Not accepted:** requiring the old side to qualify in full before a structural break is reported. A removed export breaks every client that names it whether or not the old release proved its own bodies, so a structural break needs only the two front ends. |
| 6 | 7 | A root that requires certification can move a package through a registry-to-editable transition and back without a certificate. | Accepted. Rows are classified over common names of both complete selections, and a transition is `unchecked` unless both endpoints can be frozen. |
| 7 | 1, 5, 7 | A pinned subject of a format 3 lock has no valid projected lock. | Accepted in a different form. The closure identity holds no lock at all. It is the content of the reachable subgraph. **Not accepted:** keeping the registry name and the index digest in the identity. Neither changes what is compiled, and with them a maintainer's certificate would never match a consumer's preview. |
| 8 | 5, 7 | A record can be rehashed with a false `added_modules`, and "first valid" cannot find a conflicting certificate. | Accepted, with one change. Replay recomputes every derived field, and every certificate of the pair is read. Two valid certificates with opposite verdicts fail the preview instead of giving `unchecked`, because they mean the checker is wrong. |
| 9 | 2 | An alias retargeted through another package keeps its terminal type and makes a strict client declare a new public dependency. | Accepted. The owners a strict client must declare are compared, and a new one is a break. |
| 10 | 2, 3, 7 | A private function with a new effect, a deleted second example and an added module each break a consumer that the subject's own checks pass. | Accepted in part. The effects of every function of each owner, and the attained example counts, are compared. **Not accepted:** name-resolving the consuming root inside the preview. Added modules are disclosed, and the consumer's own `check` after the update stays the gate. |
| 11 | 2 | A strengthened policy that this toolchain always refuses passes the strength comparison. | Accepted. Such a policy precludes `compatible` and yields `unknown`. |
| 12 | 6 | An update solve is the wrong solve for a floor: it either freezes unrelated packages or forgets reviewed bindings, and it admits a held yanked release as a floor. | Accepted. A bounds solve holds only the pinned root and reviewed bindings of path-only edges, and a floor must be a release of the index that is not yanked. |
| 13 | 6 | A root with no direct range and a registry selection both requires and forbids `--index`, and the ordinary test entry reloads the active selection. | Accepted. The index is required exactly when the root has a direct range. What is compiled is the graph rebuilt from the case lock. |
| 14 | 6 | Two package names that differ only in case share a case directory on a case-insensitive volume. | Accepted. The directory is the hex of the name, written by rename, and an existing file must be identical. |
| 15 | 10 | The four packages cannot build and test their interfaces from their merge bases. | Accepted. Ownership is restated, shared files are append-only, and the manager integrates the documentation. |

### Second review

| # | Section | Finding | Answer |
| --- | --- | --- | --- |
| 1 | 3, 10 | The interface between the comparison and the command is undefined, so bases and digests would be computed outside the replay path. | Accepted, with one change. The comparison object and its use are as proposed. Obligation ids keep the existing grammar, because the id parser accepts no other, and the merged program holds types, constants and specification functions only, because the validator requires a body for every other function. |
| 2 | 2 | Grants, policy, the strict opt-in, module ownership and package kind are visible to neither the front end nor the goal generator, and belong to no package. | Accepted. The command package compares them. |
| 3 | 2, 3 | An unchanged declaration skips its obligations although a private definition it reaches changed. | Accepted. An entry is skipped only when its whole transitive closure is equal. |
| 4 | 2, 3 | The direction of a refinement comparison is undefined. | Accepted. Equivalence in both directions for anything a client can both build and read. |
| 5 | 2 | Only the observable part of a constant is compared, and a public specification function can read a private field. | Accepted. The complete value is compared. A difference in private parts only is `unknown`. |
| 6 | 1, 5, 7 | The closure binds the consumer's index and lock format, so a maintainer's certificate never matches, and the consumer cannot certify the proposed pair itself. | Accepted in part. The identity is as proposed, and further drops the Git pin in favour of the source digest. **Not accepted:** writing control directories for both endpoints from the preview. An `unchecked` row carries both closure ids instead. A consumer that wants its own certificate applies the update in a copy. |
| 7 | 2, 3 | A private contract in a spec file, and its examples, are treated as public commitments. | Accepted. |
| 8 | 7, 2 | `require_certified` inside the package policy is compared and composed as if clients depended on it, and `kernels` misfires the same way. | Accepted. The key is a separate update policy, and policies are compared field by field. |
| 9 | 10, 4 | Nothing fences the trusted front end and goal generation, and the search needs interpreter internals that no package owns. | Accepted in part. The fence is as proposed. **Not accepted:** forbidding any change to the interpreter. The command package may add one new module that evaluates a clause under given values. Existing behaviour stays unchanged, and nothing the interpreter returns is evidence. The comparison of ordinary goal digests on the acceptance fixtures is made by the manager at qualification. |
| 10 | 3, 5 | Whether the new side's policy applies to a break, what a break's rows are and which break is recorded are all open. | Accepted. |
| 11 | 6 | How reviewed bindings enter a fresh solve is unspecified, and a floor that reaches a new path-only edge can never pass. | Accepted. `test --bounds` takes `--pin`. |
| 12 | 6 | The index rule contradicts itself for a root whose only registry dependency belongs to an editable member. | Accepted in part. Floors come from the root's own declarations, and the zero-floor case compiles the active selection unchanged. The index is required when the root has a direct range, as the first review proposed, and not whenever the graph has a registry declaration: with no floor nothing is resolved. |
| 13 | 10 | File ownership overlaps and has gaps, and the frozen closure has no signature. | Accepted. |
| 14 | 7 | Certificate selection contradicts itself and is unbounded. | Accepted. At most 16 certificates are replayed. |
| 15 | 6 | Concurrent runs race on lock files, and a yanked floor reports as unsatisfiable. | Accepted. |
| 16 | 5, 10 | Path edges carry manifest path text into the closure identity. | Accepted. |
| 17 | 9 | The Norito fixture can be read as two fixtures. | Accepted. The fixture is defined case by case. |

### Where the reviews disagreed

| Question | First review | Second review | Decision |
| --- | --- | --- | --- |
| Identity of a pinned subject | A canonical format 2 lock with registry and index digest | No lock, index or format in the identity | The second. The identity is over what is compiled. |
| Baseline of a structural break | The old side qualifies in full | The two front ends | The second. |
| Two valid certificates with opposite verdicts | `unchecked` | The preview fails | The second. |
| When `--index` is required | The root has a direct range | The graph has a registry declaration | The first. |
| Changes to the interpreter | Not raised | None allowed | One new module for filtering candidates. |

## Corrections found while building

Each delivered package was read line by line by the manager and reviewed as an adversary by the model that did not write it. Three statements of the contract were wrong and are corrected here. The corrected rule is what the code and the reference now say.

| Contract | What it said | Why it was wrong | Corrected rule |
| --- | --- | --- | --- |
| 11.2, type correspondence | A type reached only through results is covered by the outcome implication. | A client can keep a result in an inferred mutable binding, assign to it inside a loop and rely on the type's well-formedness after the loop. That proof needs every new member to be an old member, which no outcome implication states. Widening a private result type from `self < 5` to `self < 10` was certified `compatible` while a client's `assert v < 5` opened. | The result type of an executable function is an invariant position. A refinement or struct returned by value, hidden fields included, needs the two-way correspondence, and a replayed value on which the two sides differ is a break. A specification function's result is not, because ghost bindings are immutable. |
| 11.2, signatures | A different refinement name in a positional slot is a definite break. | The language coerces a value between refinements of one base type and raises a proof obligation. A client that type-checks against the old side may still type-check against the new. | Two source types that become equal when every refinement is replaced by its base differ only in refinements, and that difference is `unknown`. A changed carrier or a changed nominal struct or enum remains a break. Not kept: a definite break for a mutable referent or an aggregate element, where the claim would need a client able to name or obtain the old refinement. |
| 2 and 11.2, constants | A changed constant type is a structural break, and the type of a public constant is an invariant position. | The front end erases the refined leaves of a constant's type wherever the constant is used. A client cannot observe them. | A constant's type is compared after the erasure its uses receive, and the erased leaves do not enter the invariant set. |

Further decisions made during the work:

| Subject | Decision |
| --- | --- |
| Run identity of `test --bounds` | The identity also binds the digest of the active source lock. The closure identity deliberately omits pin metadata, so two locks that select one compiled closure would otherwise share a run directory and collide on the case files. |
| Visibility of the frozen closure | `Frozen`, `freeze` and `project` are crate-private. Every consumer is inside Kamotsu, and a public item would expose the crate-private source graph. |
| Registry edges in the closure record | `["registry", range]`, without the registry name. The contract fixed only the path form. |
| Interface between the command and the preview | `label(old, new, cert_dir)` returns the label, the deciding certificate and a reason, or a diagnostic when two valid certificates disagree. It was declared before either side was written, so that the two packages could be built at the same time. |
| A missing Git executable | A floor case then fails at `resolve` with status 1, as `fetch` and `update` report it. Status 3 is kept for unavailable proof or native infrastructure. |
| Proof locks during capture | The capture uses the ordinary package scan, which reads `Kamotsu.lock` where one exists. Those bytes enter no closure identity. Only the root's are used, by `test --bounds`, for admission. |

## Reviews of the delivered packages

### Typed comparison (written by Codex Astra, reviewed by Claude Opus)

| Finding | Answer |
| --- | --- |
| A widened private refinement or struct result type was certified `compatible`, although a client that keeps the result in a mutable binding across a loop loses a proof. Shown with native replay: the old client proved 15 of 15 obligations and the new one 14 of 15. | Fixed. Executable results are invariant positions (D-113). |
| The refined leaves of a constant's declared type produced breaks that no client can observe. | Fixed. Constants are compared after the erasure their uses receive (D-115). |
| A different refinement name in a signature, field, alias or base was a definite break. | Fixed. A difference confined to refinements of one base is `unknown` (D-114). |
| The length fact of a mutable slice or array was read from the declared type, so a refinement over a sequence lost it. | Fixed. The base type is used in the goal and in the witness decoder. |
| Comparison modules were numbered from the caller's owner map, so an extra key changed every obligation id. | Fixed. Modules are numbered from the program. |
| Two additions made by the fixer: private types are compared only where the same public route exposes them on both sides, and a parameter-order change is detected on erased carriers. | Accepted on review. |

Known limit, recorded in the reference: an old negative sealed example whose stated outcome lies outside the new, narrower result type is reported as invalidated.

### Frozen closures and floors (written by Claude Opus, reviewed by Codex Astra)

| Finding | Answer |
| --- | --- |
| A `--pin` naming an editable package was accepted and the cases passed. | Fixed. Refused before any case (`K0003`). |
| A pinned case read `Kamotsu.lock` again after the freeze, so two cases of one run could admit under different proof inputs. | Fixed. Every case uses the bytes captured at the freeze. |
| `freeze` with a subject accepted a pinned package that the lock's root does not reach. | Fixed. Reachability is checked from the lock alone, before any object is opened. |
| An in-memory lock without the subject's version panicked. | Fixed. Every lookup is checked. |
| Whether a yanked starting release survived a case depended on the order of package names. | Fixed. The exact starting release stays a candidate, and a completed selection keeps a yanked release only where the root or a path declaration holds it. |
| Two concurrent runs could replace each other's case lock. | Fixed. A case lock is published by hard link and never replaced. The run identity also binds the active source lock. |
| A path inside an object store entry could be frozen as an editable package. | Fixed. Any path in or under `objects/<digest>` is refused. |
| A whole-root freeze accepted an object store behind a symbolic link, which `bundle verify` refuses. | Fixed. |
| A format 3 subject needed the editable root's manifest. | Fixed. Only the lock and the pinned subgraph are read. |
| `explain K0510` promised a case lock for a root that has no source lock. | Fixed, with the wording of `K0509`. |
| A missing Git executable gives status 1, not 3. | Kept. `fetch` and `update` report it the same way. Documented. |
| The capture reads `Kamotsu.lock` of every package. | Kept. The bytes enter no identity and only the root's are used. Documented. |
| A matching `--pin` cannot be given to a root without ranges; usage errors of the parser print help in JSON mode; a start whose lock records are not in the index is `K0003` before any case. | Kept and documented. |
| The frozen interface is crate-private. | Kept. Every consumer is inside Kamotsu. |

### The `compat` command (written by Codex Astra, reviewed by Claude Opus)

The reviewer found no certificate it could forge, move or edit and still have replayed.

| Finding | Answer |
| --- | --- |
| A `compatible` certificate was issued, and replayed, for a pair where a client that passes against the old version fails against the new one. A consuming root applies its example minima and its sealed-contract rule to every public function it links. The comparison kept only the counts of functions present on both sides, so a new function with fewer proved examples, or a test made regular, went unnoticed. | Fixed. The new closure must pass the strictest specification policy the old one attains, and an empty old domain must stay empty. A regression is `unknown` (D-149). Every other policy field was audited against the rules, and the table is in the package notes. |
| `record.json` was read without a size limit and a decimal binding of any length was parsed, so replay of a forged record took time quadratic in its size. | Fixed. A record is limited to 8 MiB, the tuple arity is checked before any value, and a binding is limited to 39 digits for a machine integer and 1,024 for `int` or `nat` (D-150). |
| Removing a module without public items was reported as a break. The reviewer judged it harmless. | Kept. A client can write `mod internal;` for such a module, which is accepted against the old version and is `E0305` against the new one. The absent side is now spelled `"absent"`. |
| A certificate file was checked and then opened, so a file swapped in between could block the reader. | Fixed. Files are opened without following a link or blocking, and checked on the opened handle. |
| The test of an exhausted search never reached a comparison row. Counterfeit witnesses were tested only with a wrong count. No test withheld a semantic break when its prerequisites fail, offered a refutation of an auxiliary row, ordered structural before semantic breaks, or altered the record's bytes beyond a trailing newline. | Tests added for each. |
| A structural `incompatible` is issued when the old version has an open obligation. | Kept, as the contract states it: a structural break needs only the two front ends. Documented. |
| A forger can drop an optional equivalence group, and the certificate then lists the function under `narrowed`. | Kept and documented: `narrowed` is derived from the supplied evidence, and the label does not change. |
| A crash can leave a staging directory. A foreign directory at a certificate's digest blocks issuance. A Finder file inside a certificate invalidates it. | Kept and documented. The refusal now names the directory to remove. |

### Compatibility labels and the update policy (written by Claude Opus, reviewed by Codex Astra)

The reviewer could not install an uncertified update under `require_certified`, obtain a certified label for a pair the certificate does not cover, or apply a digest reviewed for another proposal.

| Finding | Answer |
| --- | --- |
| A refused apply added an object to the consuming control's store, and `explain K0012` promised an unchanged store. | The text is corrected. A pinned update acquires the proposed sources while it resolves, before the digest is compared and the policy decides, as a preview does. Both locks keep their bytes, and the test now checks that the store gains only objects the refused proposal names (D-154). |
| Sixteen stray files beside one valid certificate turned its row into `unchecked`. | Fixed in `compat::label`. Only digest-named entries are candidates, and a separate bound on the entries scanned answers `unchecked` with its own reason (D-151). |
| `update --apply DIGEST --cert-dir help` printed the help text and exited 0 without applying. | Fixed for every operand. A bare `help` is the help command only in the command position (D-155). |
| A package that moves between a pin and an editable directory was listed as dropped or introduced beside its transition. | Fixed. Both lists compare the complete selections (D-156). |
| An invalid `[updates]` table gave `K0003` without a location where `check` gives `O0003` or `O0004` at the line. | Fixed for an editable root, which now reports what `check` reports. Kept for a pinned root: the pinned loader checks a release's file first and folds its diagnostics into the message. Carrying them needs a structured error through the resolution that `fetch` and `test --bounds` share (D-157). |
| `K0012` carried no location. | Fixed. Each refusal points at the deciding `require_certified` key and names the endpoint when a pinned root moves. The location is in neither the record nor the digest (D-158). |

Conflicting valid verdicts are tested only through an injected labeler, because a sound issuer cannot produce them. A certificate from another toolchain build is covered by a changed `toolchain` field, not by a second build.

## The contract the implementers received

Sections 1 to 9 are the text both reviewers read. After the reviews the manager added `--pin` to the `test --bounds` command line in section 1, replaced the table of work packages in section 10, and appended section 11, which wins wherever it differs from an earlier section. File and line references are to the code at `df2c92c`. The contract cites two decisions of milestone 7 by the numbers they had then, D-82 and D-90. They are now D-87 and D-95, because master gained its own D-79 to D-83 while the milestone was being built.

`compat` decides a **directional source claim**. `compatible` requires replayed proofs that NEW preserves OLD’s public commitments. `incompatible` requires a reproducible structural break or a checked counterexample. `unknown` carries the unresolved obligation and grants no approval. A negative certificate is evidence of a break. This resolves the tension between “only `compatible` is evidence” and the required **certified incompatible** preview label. R15 (`docs/design/kamotsu-package-management.md:187`) · Adversarial review (`docs/design/kamotsu-package-management.md:230`) · Acceptance gate (`docs/design/kamotsu-package-management.md:261`)

#### 1. Commands and frozen inputs

```text
kamotsu [--package CONTROL] compat --from OLD --to NEW [--subject NAME] [--cert-dir DIR]
kamotsu [--package CONTROL] compat --from OLD --to NEW [--subject NAME] --replay CERT
kamotsu [--package ROOT] test --bounds [--index FILE [--expect-index DIGEST]] [--pin NAME=VERSION]...
kamotsu [--package ROOT] update … (--preview | --apply DIGEST) [--cert-dir DIR]
```

Global `--message-format human|json` applies throughout. OLD and NEW are local directories, resolved relative to the invocation directory. Compare the same package name, including two edits at the same version. Accept binary and library roots. A kind change is a structural break. `--subject NAME` selects a pinned package on **both** sides. It lets a maintainer issue exactly the certificate a consumer’s preview will replay.

| Endpoint | Frozen meaning |
|---|---|
| Editable directory, no source lock | Capture the root and every reachable path package once. Compile those buffers. A registry edge requires a selection. Graph discovery (`crates/kamotsu/src/package/graph.rs:362`) |
| Editable directory, format 3 | Validate the consuming lock against the captured editable manifests. Rehash selected objects, check versions and edges, and compile the same buffers. Nested locks have no authority. Mixed graph (`crates/kamotsu/src/package/graph.rs:495`) · D-90 (`kotowari/DECISIONS.md:494`) |
| Pinned control directory, bundle, or release’s `.sources` directory | Read the canonical format 1/2 lock and authenticated reachable objects. For a pinned subject, project the lock by following its edges, retain the exact pins and versions, and root it at NAME. For format 2 retain registry and index digest and normalize `root_requirement` to `=VERSION`. Apply this normalization to standalone pinned roots too. A format 3 pinned projection requires only the pinned subgraph. Lock formats (`crates/kamotsu/src/sources/lock.rs:54`) · Edge validation (`crates/kamotsu/src/sources/lock.rs:234`) · Object replay (`crates/kamotsu/src/sources/lock.rs:378`) · Release sidecars (`crates/kamotsu/src/sources/bundle.rs:82`) |

Refuse bare coordinates, registry ranges, URLs, raw object-store paths, artifacts, Ofudas, ambiguous layouts, missing or inconsistent sources, different package names and unsupported editions. `compat` performs no resolution or acquisition. Refuse `--replace`, workspace selection and plan approval on both new operations. Reject `--native` with `--bounds`. An input that cannot produce two typed surfaces is an input refusal. A typed comparison beyond the checker’s power is `unknown`.

Compile the worlds independently. Each retains one package per name and one owner per module. Use the real binary entry and its owned modules. Exclude the compiler-supplied library `main` and builtins. Reproduce declared generator outputs from captured inputs. Ownership (`crates/kamotsu/src/package/graph.rs:752`) · Module collisions (`crates/kamotsu/src/package/graph.rs:827`) · Compilation (`crates/kamotsu/src/package/local.rs:59`) · Synthetic entry (`crates/kamotsu/src/package/local.rs:180`)

#### 2. Public surface and structural comparison

Add `surface` to `FrontOutput`. Construct it in `assemble` from the live resolved environment, loaded file roles and validated `Program`. Capture field visibility and transparent-alias targets from `Env`; take evaluated constants and merged typed contracts from Core. Enumerate declarations even if nobody references them. The milestone 7 walk supplies ownership and exposure routes. Its reference list alone misses unused exports. The existing interface digest incorporates raw spec-file bytes, so a comment can change it. Syntax (`crates/makoto-syntax/src/ast.rs:283`) · Field resolution (`crates/makoto-front/src/types.rs:121`) · Alias resolution (`crates/makoto-front/src/types.rs:71`) · Assembly (`crates/makoto-front/src/lib.rs:401`) · Constants (`crates/makoto-core/src/lib.rs:108`) · Exposure walk (`crates/kamotsu/src/package/strict.rs:221`) · Interface digest (`crates/ofuda/src/inventory.rs:501`)

Key declarations by `(owner,module,name,kind)`. Record public and spec-file accessibility separately. Compare all publicly nameable declarations of the rooted closure, since consumers can name transitive modules. Include the binary entry, every old sealed example and its target. Follow private and foreign definitions needed to interpret these entries. Private helper names alone are implementation details. Normalize locals and logical binders by binding position, fields and variants by name, and constant trees by typed value. Discard spans, comments and declaration ordinals from semantic equality. Access rules (`crates/makoto-front/src/env.rs:419`) · Core IDs (`crates/makoto-core/src/lib.rs:48`) · Flat linking (`kotowari/05-toolchain.md:345`) · Example lowering (`crates/makoto-front/src/items.rs:753`)

| Fact | Decision |
|---|---|
| Names, modules and access | Removing, renaming, changing owner/kind, hiding an old export, or losing its spec-file accessibility breaks compatibility. Added exports and modules pass this check. Report added modules so every consuming root can repeat its collision check. Access (`crates/makoto-front/src/env.rs:499`) · Owned modules (`crates/kamotsu/src/package/graph.rs:256`) |
| Types and construction | Preserve nominal struct/enum identity, normalized alias target, visible field names and types, and `Copy` where previously available. An externally constructible struct must accept every old literal with exactly its old fields. Adding or removing an enum variant breaks old construction or exhaustive matching. Reordering named fields/variants passes after name remapping. Gaining access or `Copy` passes. Hidden layout changes with no established value correspondence yield `unknown`. Literals (`crates/makoto-front/src/exec.rs:973`) · Patterns (`crates/makoto-front/src/patterns.rs:145`) · Copy (`kotowari/01-language.md:363`) |
| Constants and callables | Changed observable constant value/type, arity, parameter order or mode (`value`, shared, mutable, ghost), base type, or invariant nominal signature is structural. Compare source types before logical erasure. Preserve exact mutable-referent and aggregate element types. Compare predicates of corresponding refinements semantically. Parameter spelling may change consistently. Record result, clauses, measure, declared effects and test classification. Preserve the old regular function’s policy coverage if NEW marks it as a test. Contract merge (`crates/makoto-front/src/items.rs:433`) · Typed function (`crates/makoto-front/src/items.rs:518`) · Loan typing (`crates/makoto-front/src/exec.rs:1462`) |
| Grants and policy | A newly granted `(owner,capability)`, enlarged callable effect set, removed public dependency promise, or disabled strict opt-in is structural. Compare resolved package policies by `new.compose(old) == new` for retained owners. Weakening breaks compatibility. Strengthening requires qualification under NEW. Compare actual granted/used/reachable sets against policy. Preserve artifact-time requirements as declarations for release verification. Manifest policy (`crates/ofuda/src/manifest.rs:34`) · Composition (`crates/ofuda/src/policy.rs:166`) · Compiler policy (`crates/kamotsu/src/package.rs:124`) |

#### 3. Semantic obligations and trust

Use **side-qualified Ukehi goals**. Build a proof-only definition context from the two typed programs. Assign collision-free generated module names by side and sorted original module identity. Remap every definition and call, including recursive calls. Align nominal carriers only after checking their recursively corresponding fields, variants and erased field carriers. Compute each side’s well-formedness predicates in its own type environment. An unsupported correspondence leaves the affected obligation open.

Generating Makoto source wrappers was the alternative. Wrappers would need privileged access to private definitions, reconstruction of sealed declarations and an artificial entry snapshot. Ukehi already represents arbitrary binders, hypotheses, results and final referents directly. Use its typed renderer and ordinary `Goal`/`Obligation` emission. Goal representation (`crates/ukehi/src/model.rs:122`) · Carriers and well-formedness (`crates/ukehi/src/render.rs:146`) · Emission (`crates/ukehi/src/emit.rs:136`)

For a callable, `x` contains **every** entry value in formal order, including ghosts and initial referents. `y` contains the result, including unit, then final mutable referents in formal order. `Preᵢ` comprises parameter well-formedness, refinements and ordered requirements. `Postᵢ` comprises outcome well-formedness, refinements, preserved array/slice shape, frame and ordered guarantees. Evaluate the whole operand of `old` in `x`. Outside `old`, only mutable referents take their final values. The ordinary disjoint-loan rule preserves everything outside those referents. Entry and outcome construction (`crates/ukehi/src/enumerate.rs:152`) · Call frame (`kotowari/04-verification.md:317`) · Meaning of `old` (`kotowari/02-specification.md:108`)

| Entry | Required proof |
|---|---|
| Exec function or lemma | `PreOld(x) ⇒ PreNew(x)` and `PreOld(x) ∧ PostNew(x,y) ⇒ PostOld(x,y)`. Lemmas have unit outcome and no mutable frame. Decide `effectsNew ⊆ effectsOld` by exact set inclusion. Establish new entry admissibility before using the new postcondition. Split conclusions in declaration order. Prove definedness under preceding established guards. Old outcome well-formedness belongs in the conclusion. Declaration obligations (`crates/ukehi/src/enumerate.rs:178`) · Refinement expansion (`kotowari/02-specification.md:326`) |
| Public specification function | Prove old-domain inclusion and equality of old/new unfolded values on every old-domain input, including result well-formedness. Follow changed private or foreign callees even when the public body text is identical. For an exported refinement usable in both directions, prove equivalent membership on its common base. Unfold access (`crates/makoto-front/src/proof.rs:24`) · Spec domains (`kotowari/02-specification.md:176`) |
| Old sealed example | Interpret the old closed arguments, ghost values, proposed result and final referents with **OLD’s** definitions. Rebind only the callee to NEW. Prove input and outcome well-formedness, shape and every new requirement. Then prove the conjunction of new ensures for `==`, or its negation for `!=`. Retain deleted old examples as obligations. A deleted observed target is a structural removal. Implementation-file examples participate in ordinary qualification. Example goals (`crates/ukehi/src/enumerate.rs:317`) · Sealed polarity (`kotowari/02-specification.md:489`) · Implementation examples (`kotowari/01-language.md:734`) |

For v1 every compatibility proof uses the installed `makoto-linear/3` profile, whatever proof lock either directory holds. `compat` reads no proof lock and writes none. A package that qualifies only under the Lean profile is `unknown`, with that reason.

**Qualification (rule C0).** Regenerate both ordinary goal lists, admit definitions, recheck termination and measure definedness, require an empty ledger and apply compiler and source-specification policy. A changed valid measure may pass. OLD must qualify in full to serve as baseline; if it does not, the answer is `unknown`. Green requires NEW’s full qualification and every comparison goal. Red must not need NEW’s full qualification: removing a guarantee usually opens a proof in a NEW caller, and that open proof cannot mask the checked refutation. For a semantic red, require of NEW exactly its *specification-level* obligations: every obligation of a specification function, a refinement type or a constant, and the declaration obligations (well-definedness of clauses and measures) of every function and lemma. Obligations raised inside an executable body, a lemma’s proof block or an example of NEW are not required for red. Both ledgers must be empty. A structural red needs only that both sides pass the front end. If a required obligation is open, the answer is `unknown`. Compiler admission (`crates/kamotsu/src/compiler.rs:65`) · Scoped specification policy (`crates/kamotsu/src/certify.rs:248`) · Recursive admission (`crates/kamotsu/src/native_proof/mod.rs:93`) · Transfer’s artifact policy (`examples/transfer/Kotowari.toml:17`)

The new trusted code is surface extraction, structural comparison, cross-world binding and goal generation, typed witness substitution, and the certificate coverage/binding checks. Keep native translation, wire interpretation and `kernel.mkt` unchanged. Use the existing regenerated-base replay path. A cache hit, producer success or goal digest alone establishes no verdict. Proof generation (`crates/kamotsu/src/prove.rs:81`) · Replay (`crates/kamotsu/src/native_proof/mod.rs:437`) · Audited kernel check (`crates/kamotsu/src/native_proof/kernel.rs:19`) · Primary checkout’s trust agreement (`AGENTS.md:7`)

#### 4. Checked counterexamples

Search is untrusted. Seed it with old sealed tuples, small scalars `0,1,2`, booleans, source literals and their neighbors, and sequences of length 0–2 over small elements. Enumerate products by increasing total size, including candidate **final** states independent of execution. Budget 65,536 tuples per obligation. The interpreter may suggest candidates using its current/old/result environments. Its resource and domain stops supply no evidence. Interpreter environments (`crates/makoto-interp/src/spec_eval.rs:24`) · Value checks (`crates/makoto-interp/src/spec_eval.rs:219`)

For a universal goal `∀z. Γ(z) ⇒ φ(z)`, decode the candidate against the regenerated binder types. Generate a **closed goal with no hypotheses** proving `Γ(w) ∧ ¬φ(w)`, including all guards needed to evaluate the failing clause. Serialize and independently replay its proof. For a sealed example, regenerate the old tuple and prove the negation of the failing new example component with preceding guards established. Illegal values, failed proof search, unsupported quantification, and exhausted budgets yield `unknown` unless another checked break decides the pair.

#### 5. Certificate and replay

Use Makoto canonical JSON, strict decoding, no trailing newline. Define `H(tag,v) = digest(Source, canonical([tag,v]))`. Tags are `makoto.compat-closure.v1`, `makoto.compat-baseline.v1` and `makoto.compat-certificate.v1`. The certificate digest covers the complete record, excluding its own digest. Canonical decoding (`crates/makoto-base/src/canon.rs:44`) · Digest framing (`crates/makoto-base/src/digest.rs:1`)

| Record | Fields and ordering |
|---|---|
| Closure | `{root,kind,version,source_lock,nodes}`. `source_lock` is the canonical selection digest, projected as above for pinned subjects, otherwise null when absent. Nodes sorted by package name contain `{name,version,pin,source,policy,modules,edges}`. Pin is null or `{url,revision,sha256}`. Use the existing per-node source digest including generator tool/inputs, sorted owned modules, and decoded edge map. Editable absolute paths and historical proof-lock preferences are excluded. Snapshot identity (`crates/kamotsu/src/package/plan.rs:34`) · Pin (`crates/kamotsu/src/sources/objects.rs:17`) |
| Baseline | `H(baseline-tag,[oldClosureID,oldRoot,oldVersion,oldPolicyDigest,oldInterfaceRecords,oldOrdinaryBase,"source-substitution/1"])`. Derive it from the requested OLD. |
| Certificate | `{schema,checker,from,to,baseline,toolchain,verdict,added_modules,bases,goals,break}`. `schema` is `makoto.compat-certificate.v1`, `checker` is `kamotsu-r15/1`, `from/to` are full closure records. Record the complete native `Toolchain`. Bases map phase to regenerated base digest. Goal rows are `[phase,id,goal_digest,evidence_digest]` in regenerated order within `old,new,comparison,refutation`. Green covers all required rows. Red covers the baseline and exactly the break’s prerequisites and refutation, or its recomputed structural delta. `break` is null, `{item,rule,old,new}`, or `{item,rule,goal,bindings}`. Toolchain fields (`crates/kamotsu/src/native_proof/mod.rs:64`) · Goal/base digests (`crates/ukehi/src/emit.rs:36`) |
| Bindings | Array in goal-binder order. Encode integers as canonical signed decimal strings, booleans as JSON booleans, unit as null, sequences as arrays, options as `["none"]` or `["some",v]`, enums as `[qualifiedType,variant]`, structs as `[qualifiedType,{field:value,…}]`. Decode by expected type and reject surplus values. Decimal strings cover `u64::MAX`. Canonical numeric limit (`crates/makoto-base/src/canon.rs:136`) |

Atomically publish `DIR/<oldHex>/<newHex>/<certHex>/{record.json,evidence/}` after replay. Default DIR is `<CONTROL>/target/kamotsu/compat/v1`, with CONTROL defaulting to the working directory. `CERT` names `record.json`. `--replay` reconstructs the pair, baseline, policy, ordered goals and break from its explicit inputs, verifies directory and evidence digests, and replays only supplied evidence. Reject missing, extra, duplicate, reordered or mismatched rows. Never issue an `unknown` certificate. Evidence bundle reader (`crates/ofuda/src/evidence.rs:91`) · Replay-only interface (`crates/kamotsu/src/proof_profile.rs:178`)

#### 6. `test --bounds`

A floor is an **inclusive declared stable endpoint**. Compute it from `VersionRange`’s parsed Cargo comparators. Makoto versions are stable `u32.u32.u32` triples. Range implementation (`crates/ofuda/src/names.rs:74`) · Explicit-floor decision (`docs/design/2026-12-04-kamotsu-round2-review.md:39`)

| Parsed form | Floor rule |
|---|---|
| Bare/default caret, `^`, `~`, `=`, `>=`, numeric-prefix wildcard | Contribute the stable numeric endpoint, zero-filling omitted components. Thus `1`, `^0.2`, `~1.4`, `=2.3` and `1.2.*` contribute `1.0.0`, `0.2.0`, `1.4.0`, `2.3.0` and `1.2.0`. |
| `*`, upper bounds, strict `>`, prerelease endpoint | Contribute no inclusive Makoto release. Never invent a successor or choose the oldest available index entry. |
| Comma conjunction | Take the greatest contributed endpoint and require it to fit and match the **entire** range. Otherwise refuse. Other syntax follows the pinned parser’s acceptance or error. |

Use the root’s **direct registry declarations**. Path edges advertise no range and remain ordinary graph inputs. For formats 2/3 `--index FILE` is required, as it is for `fetch` and `update`; there is no default file. Its registry and digest must match the active lock, and `--expect-index`, if supplied, must also match. A root with no registry declaration takes no `--index`. Freeze editable buffers once. Run one fresh solve per direct range in package-name order with its floor as an exact operator constraint, then a joint solve with all floors. Other ranged choices use normal newest-first admissible backtracking. Hold the format 2 root’s exact version **and Git pin**. For format 3 seed editable names, ownership and requests. Preserve starting reviewed pins needed for otherwise-unbound pinned sibling paths. Refuse a newly unbound path. Preserve authentication, yank handling and graph checks. Local Git checkouts may supply new objects offline. Solver (`crates/kamotsu/src/sources/registry.rs:251`) · Candidate selection (`crates/kamotsu/src/sources/registry.rs:855`) · Path bindings (`crates/kamotsu/src/sources/registry.rs:1132`) · Mixed solve (`crates/kamotsu/src/sources/commands.rs:438`) · New-pin authentication (`crates/kamotsu/src/sources/objects.rs:469`)

For every solved case, **persist the lock before compiling**. Use `target/kamotsu/bounds/v1/<runHex>/{one/<name>,joint}/Kamotsu.sources.lock` and `SourceLock::bytes()` in the original mode. `runHex` is `H("makoto.bounds-run.v1",[initialClosureID,indexDigestOrNull,rootProofLockDigestOrNull,toolchainBuild])` in hex. Run ordinary linked `compiler::check`, then ordinary interpreted tests and examples on that exact admitted package. Factor the loaded-package portion of `test`; invoking `prove` would write the active proof lock. Continue through joint even after failure. Missing floors, unsatisfiable assignments, source errors, open proofs or failed tests fail the run. Unsolved cases have null lock. Preserve both active locks. With zero ranges, run joint once; an all-path editable root records null selection, an exact-catalog root retains format 1. Lock encoding (`crates/kamotsu/src/sources/lock.rs:124`) · Ordinary test (`crates/kamotsu/src/commands/test.rs:12`) · Proof-lock write (`crates/kamotsu/src/commands/prove.rs:182`)

#### 7. Preview and policy

For every common package whose pin or version changes, including forced moves, downgrades and same-version repins, project the two **actual selections** as in §1. Use authenticated manifest versions for exact catalogs. Look under the oriented pair directory. Replay candidates in certificate-digest order and choose the first valid certificate. Missing, invalid, unsupported or conflicting valid verdicts produce `unchecked` with a reason. Introductions and removals retain their existing records. Format 3’s starting projection uses lock records and authenticated pins even if an old editable directory has disappeared. Proposal construction (`crates/kamotsu/src/sources/commands.rs:836`) · Editable starting pins (`crates/kamotsu/src/sources/commands.rs:1211`) · Forced outcomes (`crates/kamotsu/src/sources/commands.rs:1334`)

Add package-policy key `[updates] require_certified = true` in `Kotowari.toml`, default false, composed by OR. Omit false from canonical policy output to preserve existing policy identities. Apply the consuming root’s policy, using either endpoint’s requirement when the pinned root itself moves. Preview remains available when blocked. Apply requires `certified_compatible` on every changed common pin under that policy. Initial fetch keeps its existing selection rules.

Hash the entire augmented proposal as `H("makoto.source-update.v3",review)` before adding `proposal_digest` and `applied`. Retain `proof_impact:"pending"`. Apply recomputes labels, evidence digests, policy and proposal, then performs the existing guarded install. A v2 approval, changed certificate, or changed starting lock cannot authorize it. Publication and bump enforcement belong to the later publish command. Existing digest/install boundary (`crates/kamotsu/src/sources/commands.rs:1038`) · D-82 (`kotowari/DECISIONS.md:426`) · Publication milestone (`docs/design/kamotsu-package-management.md:213`)

#### 8. Records, diagnostics and exit status

Use `makoto.kamotsu.message.v0` JSON lines. Human labels are **certified compatible**, **certified incompatible**, **unchecked**. Reporter (`crates/kamotsu/src/report.rs:13`) · Exit conventions (`kotowari/05-toolchain.md:98`)

| Kind | Required fields beyond `schema,kind` |
|---|---|
| `compat` | `package,from,to,baseline,verdict,added_modules,break,open,certificate,replayed`. Endpoints and certificate are digests. `open` lists `{item,rule,goal,reason}`. Unavailable values are null. |
| `bounds_case` | `case` (`one` or `joint`), `package` (null for joint), `floors` map, `lock`, `lock_path`, `stage` (`floor`, `resolve`, `check`, `test`, `done`), `passed`, `reason`. |
| `bounds` | `root,run,index,cases,passed`, with `cases` the case count. |
| Existing `update` | Add sorted `compatibility:[{package,old_version,new_version,from,to,label,certificate,reason}]`, `require_certified`, `apply_allowed`. Label values are `certified_compatible`, `certified_incompatible`, `unchecked`. |

| New code | Message template |
|---|---|
| `K0010` | `cannot freeze {side} compatibility input {path}: {reason}` |
| `K0011` | `compatibility inputs name different packages: {old} and {new}` |
| `K0209` | `compatibility break in {item}: {rule}` |
| `K0210` | `compatibility unknown for {item}: {reason}` |
| `K0211` | `compatibility certificate rejected: {reason}` |
| `K0508` | `{package} range {range} has no usable declared inclusive floor` |
| `K0509` | `cannot resolve bounds case {case}: {reason}` |
| `K0510` | `bounds case {case} failed during {stage}: {reason}` |
| `K0012` | `update requires certified compatibility for {package}: {label}` |

Attach the underlying diagnostic, logical path and span where available. `compat` and `--replay` return 0 for green, 1 for checked red or invalid input/certificate, 2 for usage, 3 for unknown or unavailable infrastructure. Invalid input or certificate produces a diagnostic without a verdict record. Bounds returns 0 only if all cases pass, 1 for ordinary failure, 3 for infrastructure-only failure. Successful preview returns 0 even when `apply_allowed=false`. Policy-blocked apply returns 1. Existing diagnostic allocations (`crates/kamotsu/src/codes.rs:33`)

#### 9. Offline regression gate

Run CLI tests in temporary roots with local Git repositories, separate control directories and networking disabled. Use the existing local registry fixture pattern. Fixture construction (`crates/kamotsu/tests/editable_registry.rs:71`)

| Test name | Required assertion |
|---|---|
| `transfer_comment_replays` | Copy `examples/transfer` twice. Edit a spec comment. Distinct closure IDs, green, then green replay with search disabled. |
| `transfer_failed_balance_counterexample` | Delete only the failed-transfer guarantee. Red despite any open caller proof. Replay accepts entry `(2,5,3)`, result `false`, final `(1,6)` or another demonstrated violation. The tuple satisfies the surviving conservation clause. Contract (`examples/transfer/src/bank.spec.mkt:4`) · Affected caller (`examples/transfer/src/main.mkt:30`) |
| `search_sorted_counterexample` | In a copy of `examples/search`, replace `sorted`’s body with `true`. Replay a spec-equality break on `[1,0]`. Public predicate (`examples/search/src/search.spec.mkt:5`) |
| `rate_unfolds_through_private_helper` | Change only the helper behind public `rate(x)` from `x` to `x+1`. Replay red at zero. An equivalent helper rewrite passes with proof. |
| `pick_replays_old_observation` | Narrow `{0,1}` to `{1}` and remove old `pick()==0` from NEW. Contract implications pass, old sealed example yields red. Exercise negative polarity, old helper calls, ghosts and `before => after` separately. |
| `surface_source_facts` | Unused export removal, hidden field, lost constructor/Copy, added enum variant, changed constant, lost sealed access, widened effect/grant and weakened policy each produce a specific structural delta. Reordering, equivalent aliases, and added modules pass. A consuming collision still fails. |
| `typed_entry_and_frame` | Detect strengthened ghost/refined entry and weakened result/final referent. Reject counterfeit breaks using an out-of-range word, altered shared referent, wrong slice length, swapped entry/final values or false antecedent. Exercise compound `old`. |
| `unknown_is_not_a_break` | An unalignable hidden representation and an exhausted producer each yield unknown without a certificate. A stronger proved postcondition preserving old examples yields green. |
| `certificate_cannot_move` | Reject reversed endpoints, same coordinates with changed transitive pin, changed baseline/toolchain/schema, omitted goal, altered tuple, substituted proof and noncanonical bytes. |
| `norito_sha2_floor_matrix` | Build a small Norito registry fixture calling `sha256::schema_hash`, present only in SHA-2 `1.1.0`; declare `^1.0` and a second independent ranged dependency. Newest passes. SHA-2-only and joint fail at the missing symbol. The other single passes. Parse and assert all three retained locks in both modes. The checked-in example supplies the call and uses a path manifest. Call (`examples/norito/src/main.mkt:16`) · Manifest (`examples/norito/Kamotsu.toml:22`) |
| `floor_forms_and_conflicts` | Table-test every range row, absent/yanked floor, conflicting diamond, joint-only conflict, failed proof after successful resolution, empty range set, fixed pinned root and unchanged active locks. |
| `preview_replays_actual_pair` | Exercise all three labels, forced multi-update, catalog repin, wrong transitive closure, v2 approval, removed certificate between preview/apply, and policy refusal before install. |

#### 10. Delivery in four work packages

All work is on top of `kamotsu/milestone-8` (commit `df2c92c`). Each package has its own worktree and branch, exclusive ownership of the files listed, and is merged by the manager after review. A and B start together. C starts from the merge of A and B. D starts from the merge of C.

| Package | Ownership | Delivers |
|---|---|---|
| A — Typed comparison | New modules only: `crates/makoto-front/src/surface.rs`, `crates/ukehi/src/compat/`, the `surface` field of `FrontOutput` with its construction in `assemble`, and tests of those two crates. Nothing in `crates/kamotsu`, nothing in `crates/makoto-interp`. | The typed rows of §2. `ukehi::compat::Context` and the comparison and refutation obligations (§11.2). Unit tests for every typed row of §2 and every row of §3, each with a negative control. |
| B — Frozen closures and floors | `crates/ofuda/src/names.rs` (the floor of a range), a new `crates/kamotsu/src/package/frozen.rs` (§11.5), a new `crates/kamotsu/src/bounds.rs`, the bounds solve in `crates/kamotsu/src/sources/`, `crates/kamotsu/src/commands/test.rs`, tests `crates/kamotsu/tests/bounds.rs`. | §6 with §11.6, and the closure record with tests for its identity. |
| C — Evidence and command | A new `crates/kamotsu/src/compat/` (including `surface.rs` for the manifest-level rows of §2), proof-driver adapters, a new public module in `crates/makoto-interp` for candidate filtering (§11.4), tests `crates/kamotsu/tests/compat.rs`. | §1, the manifest-level rows of §2, qualification (§11.3), search and checked refutation, certificate production and replay, the `compat` records, and `label(old: &Frozen, new: &Frozen, cert_dir: &Path)` for package D. |
| D — Labels and policy | The update proposal in `crates/kamotsu/src/sources/commands.rs`, update dispatch and `--cert-dir` in `main.rs`, a separate `UpdatePolicy` (§11.7), tests `crates/kamotsu/tests/compat_labels.rs` and the affected `source_updates`, `editable_updates` and `editable_registry` assertions (schema v3). | §7 with §11.7. |

**Shared files are append-only.** Each package adds its own delimited block and changes nothing outside it: `crates/kamotsu/src/codes.rs` and `commands/explain.rs` (B: `K0508` to `K0510`; C: `K0010`, `K0011`, `K0209` to `K0211`; D: `K0012`), `main.rs` (each package adds its own flags, dispatch arm and `HELP` lines), `lib.rs` (B adds `pub mod bounds;`, C adds `pub mod compat;`), and the three documents below (each package appends its own section). A and B run in parallel, so A writes nothing in `crates/kamotsu` and B writes nothing in `crates/makoto-front` or `crates/ukehi`.

Documentation is part of each package for what it delivers: the reference `kotowari/05-toolchain.md`, `crates/kamotsu/NOTES.md`, the `HELP` text in `main.rs`, `kamotsu explain` for each new code, and decisions in `kotowari/DECISIONS.md`. Decision numbers for this milestone start at **D-110** (D-104 to D-109 are reserved for other work): A uses D-110 to D-119, B D-120 to D-129, C D-130 to D-139, D D-140 to D-149. Unused numbers stay unused.

**What must hold, and what may be `unknown`.** Must: the three verdicts are sound as stated at the top; the acceptance cases of row 8 (§9 `transfer_comment_replays`, `transfer_failed_balance_counterexample`, `search_sorted_counterexample`, `rate_unfolds_through_private_helper`, `pick_replays_old_observation`, `norito_sha2_floor_matrix`); independent replay of every certificate; both floor assignments with kept locks; the three labels. May be `unknown`, stated in the report and the reference: a hidden representation change without an established value correspondence, a changed recursive specification function, a carrier the native profile cannot transport, an exhausted search budget, a package that needs the Lean profile.

The contract then gave the implementers their working rules: one worktree each, no commits, no network, the cargo command form, and to stop and report instead of changing `kernel.mkt`, `kernel.rs`, the goal translation or the wire decoder.

**Open risk and first cut.** The source establishes the proof interfaces, but cannot establish native coverage of every new cross-version goal. Keep unsupported carrier transport, recursive comparisons and expensive searches at `unknown`. Cut additional search heuristics first. Preserve independent replay, both floor assignments, and all four semantic-break acceptance cases. This was a read-only design pass at `df2c92c`. The milestone tests above are acceptance requirements, not reported executions.

#### 11. Binding amendments after the adversarial reviews

##### 11.1 What the verdicts mean (all packages)

- **The claim.** Contracts bound behaviour from above, and the sealed examples of a release are its only commitments from below. `compatible` certifies that every client that type-checks and proves against OLD does so against NEW, with one stated exception: a client's own `example` item that names a function of the subject. For that exception the certificate and the record carry `narrowed`: every retained public executable function for which equivalence of the old and new `ensures` conjunctions on OLD-admissible entries was not proved. `compat` attempts that equivalence whenever the outcome implication was needed. A narrowed guarantee does not change the verdict. Rejected: requiring equivalence for `compatible`, which would make every strengthened guarantee a breaking change against the three implications of the approved design.
- **Only public preservation rules decide a semantic break.** A failed auxiliary transport, private well-formedness or qualification goal yields `unknown`, never `incompatible`.
- **Old sealed examples.** Replay an old sealed example only when its target is publicly nameable in OLD or is the binary entry. Examples of private targets belong to each side's ordinary qualification. Deleting or changing a private target is not a break.
- **Several breaks.** The certificate records the first: structural before semantic, then §2 key order, then obligation order. Two runs on the same inputs issue byte-identical certificates.

##### 11.2 Typed comparison (package A, consumed by C)

- **Fence.** A adds code only in the new modules named in §10. For every existing input, the output of ordinary `ukehi::enumerate` and `ukehi::emit`, `RULE_VERSION`, Core and every diagnostic stay byte-identical. `crates/ukehi/tests/golden/` is unchanged. The canonical Core of `kernel.mkt` still matches `AUDITED_CORE_DIGEST`, with that constant unedited. A may add a provenance field to the obligation model (declaration, body, body exit, example) provided ids, goal text and digests do not move; C needs it for §11.3. Run `cargo test --locked --offline -p ukehi` and `-p makoto-front` in full, and `-p kamotsu --lib native_proof::lower::tests`, and report the counts.
- **One comparison object.** A delivers `pub struct ukehi::compat::Context { pub program: makoto_core::Program, pub obligations: ukehi::Obligations, pub entries: Vec<Entry> }` built from the two typed programs and, for each side, `owners: &BTreeMap<String, String>` (module to package). `program` is proof-only: every type, constant and specification function of either side that a compared entry reaches, private and foreign included, with each original module of side S renamed `compat_<s>_<k>` (`s` is `old` or `new`, `k` the module's index in that side's sorted module names) and every definition and call remapped, recursive calls included. `makoto_validate::validate` must accept `program`; if it cannot be made to, stop and report. `entries` gives, for each obligation, its public key `(owner, module, name, kind)`, its rule, and for each goal binder the source type, the side whose domain it ranges over, its role (entry, result, final referent, base value) and its guards.
- **Ids and classes.** Obligation ids use the existing grammar (`ukehi::proofs::parse_id`), with the renamed OLD module and the entry's name as module and item, and no new class: `precondition` for `PreOld ⇒ PreNew`, `postcondition` for the outcome implication and for `ensures` equivalence, `spec_wf` for domain inclusion and unfolded equality, `refinement` for type correspondence, `example` for an old sealed example. Ids are a deterministic function of the sorted entry keys.
- **Bases and replay come from the same program.** C computes every base and goal digest only with `ukehi::emit(&ctx.program, &ctx.obligations)`, derives the native unfolding tables from `ctx.program`, and replays only through the existing native check. `ukehi::compat::refutation(&ctx, key, bindings)` returns a `Context` whose `program` is byte-identical to the comparison program and whose single closed obligation proves, in order, the closed antecedents, the definedness guards and the negated conclusion. Entries are decoded in the OLD domain and outcomes in the domain of the failing rule; an ill-typed, out-of-range or wrong-length value is rejected at decoding. In bindings, a qualified type is the OLD declaration's `owner/module::name`.
- **When an entry may be skipped.** Generate the §3 obligations for every compared entry. An entry is skipped only if its normalized typed declaration and the normalized declarations of its whole transitive closure are equal after side renaming: every type, refinement predicate, alias target, constant value, specification-function body and callee it reaches, private and foreign included. The result lists each skipped entry with the closure digest that justified it. "Changed contract" in the design means a difference in that closure.
- **Type correspondence.** For every type that is publicly nameable, or reachable from a public field, an element of a public aggregate, a mutable referent or a public constant's type, and whose closure differs, prove `∀v: base. wf(v) ⇒ (wfOld(v) ⇔ wfNew(v))`, each side's full well-formedness computed in its own definition environment, recursively through private and foreign refinements. Identical names, field carriers or public syntax do not discharge it. A type reached only through value or shared-reference parameters is covered by `PreOld ⇒ PreNew`, and one reached only through results by the outcome implication. A replayed closed value on which the two differ is a break; an unestablished correspondence is `unknown`.
- **Signatures.** Green needs identical source types in every positional slot after alias expansion: the same nominal struct, enum and refinement names, the same mode, and the same array or slice form. Parameter spelling may change consistently. A difference is `incompatible` only when it is one of: a different arity or parameter order, a different mode, a different nominal type or refinement name, a different base type other than a shared `&[T; n]` becoming `&[T]`. Any other difference, including that array-to-slice change, is `unknown` in this milestone.
- **Constants.** Compare the complete evaluated value of every public constant, private fields included, after field-name remapping. A difference in a publicly readable part is a structural break. A difference only in private parts, or across a hidden representation change, is `unknown`.
- **Aliases.** The typed surface records, for each externally nameable transparent alias, its resolved target. The owner requirement of R14 is compared by C (§11.3).

##### 11.3 Manifest-level comparison and qualification (package C)

- **C owns the manifest-level rows of §2**, in `crates/kamotsu/src/compat/surface.rs`: package kind, granted capabilities per owner, resolved package policy, `strict_dependencies`, `visibility = "public"` edges, module ownership and added modules, and three linked facts: the set of effects declared by any function of each owner, tests and private functions included (NEW must be a subset of OLD); the attained proved positive and negative example counts of each retained public function (they must not decrease; a replayed old tuple creates no NEW example); and, for each externally nameable alias, the owners the R14 exposure walk requires a strict client to declare publicly (NEW's must be a subset of OLD's). C merges A's typed findings and its own in key order, keying manifest findings `(owner, "", fact, "manifest")`.
- **Policy.** Compare `Policy` field by field: `minimum_stage`, the example minima, `families`, `empty_ledger`, `verified_dependencies`, `public_contracts_in_spec_files`, `sequential_only` and `capabilities` by the composition rule; `kernels`, `reviewers` and `rebuild` are recorded and are not compatibility facts. Apply `Policy::static_refusals` per owner during baseline and green qualification: a strengthened policy that this toolchain always refuses precludes green and yields `unknown`.
- **Qualification replaces rule C0 of §3.**
  - Every certificate needs both sides to pass the front end.
  - *Structural red:* nothing more. No proofs, no proof rows. The certificate still carries the baseline digest.
  - *Semantic red:* OLD qualifies in full (goals, definition admission, empty ledger, compiler and source-specification policy). NEW passes definition admission and termination, has an empty ledger and proves its specification-level obligations, selected by the provenance A records: every obligation of a specification function, refinement type or constant, and the declaration obligations of every function and lemma. NEW's compiler and source-specification policies are not applied. Then the closed public refutation replays.
  - *Green:* both sides qualify in full, and every comparison obligation replays.
  - Never count an unreplayed goal as proved, in particular when counting examples for policy.
  - Rows: green holds every `old`, `new` and `comparison` row; semantic red holds all `old` rows, NEW's specification-level rows and the refutation rows.
- **Added modules** are reported in the certificate and the record. Not accepted from the review: name-resolving the proposed consumer inside the preview. The consumer's own `check` runs after every update and stays the gate; the reference says that a certified label with added modules does not promise that the root still resolves.

##### 11.4 Search and refutation (package C)

- The interpreter only filters candidates. C may add one new public module to `crates/makoto-interp` that evaluates a clause under explicit entry, final and result values; existing behaviour, outputs and tests of that crate stay unchanged. Nothing the interpreter returns is evidence.
- Gate delivery on the row 8 fixtures and independent replay before adding any search heuristic beyond the seeds of §4.

##### 11.5 Frozen closures (package B, consumed by C and D)

- B's first change defines, in `crates/kamotsu/src/package/frozen.rs`: `pub struct Frozen { pub closure: ClosureRecord, pub id: Digest, pub graph: CapturedGraph }`, `pub fn freeze(dir: &Path, subject: Option<&str>) -> Result<Frozen, Diagnostics>` and `pub fn project(lock: &SourceLock, objects: &Path, subject: &str) -> Result<Frozen, Diagnostics>`. `Frozen` also exposes what C needs to compile the closure and to read per-owner manifest facts (grants, policy, strictness, public edges, owned modules). C and D use only these.
- **The closure record is `{root, kind, version, nodes}`**, replacing the record of §5. It holds no lock digest, index digest, registry name, lock format or Git pin. Each node is `{name, version, source, policy, modules, edges}`, where `source` is the existing per-node source digest (`package/plan.rs`, `source_digest`) and a path edge is encoded as `["path", targetName]` without path text. The identity is over what is compiled: two projections of the same subgraph, from any lock format or index, and an editable directory holding the same compiler-read files, have the same closure id. B proves that by test; if the existing source digest differs between an editable directory and a pinned object with equal files, B stops and reports. Relocating the tree leaves the id unchanged; a changed transitive source, version, policy, owned module or edge changes it.
- `--subject NAME` and the preview both use `project`: the subgraph reachable from NAME, rooted at NAME. There is no projected lock, so the lock-format questions of §1 do not arise.

##### 11.6 `test --bounds` (package B)

- **Which floors.** Floors come from the registry declarations of the root package's own manifest. An editable member is tested when it is itself the root.
- **`--index`.** With zero direct ranges, take no index: replay the unchanged active selection in its original format if there is one, record it as the joint lock (a lockless all-path root records null), and check and test once. With one or more, require a valid starting selection and `--index`; its registry and digest must match the active lock, and `--expect-index`, if given, as well.
- **Bounds solve.** Each case resolves with: `pins` = the case's floors plus every `--pin NAME=VERSION` (repeatable, part of `runHex`, applied to every case); held = the pinned root's version and source (format 2), and, for a package reached through a path declaration of a pinned package without a root range or case pin, its exact starting version and pin; nothing else held. Every other package is chosen fresh, newest first, with ordinary backtracking. The rule for path declarations applies even when the edge appears only after an older candidate is chosen. A reached path-only package with no starting binding fails the case with `K0509` and names `--pin NAME=VERSION`. Starting packages that the case no longer reaches impose nothing.
- **A floor must be a real release.** Each forced floor must exist at that exact version as a non-yanked release of the index, also when the active lock holds it. A yanked floor fails its case at stage `floor` with `K0508` and reason `floor X is yanked`; an absent one the same way with `floor X is not in the index`.
- **What is compiled is what is recorded.** For each solved case, verify the selected floor versions, write the canonical lock, and pass the graph reconstructed from that lock and the frozen editable buffers directly to linked compilation. Run the interpreter on the verified package that compilation returns. Assert that the compiled selection's digest equals the reported case digest, on failing cases too. Do not reload the control directory's active selection.
- **Case files.** The individual case directory is the lowercase hex of the package name's bytes; the record gives the name and the actual path. Write each lock to a temporary file and rename it into place; an existing file must be byte-identical or the case fails with `K0509`. Neither active lock is in the writing path.
- **The Norito fixture of §9 (`norito_sha2_floor_matrix`).** The root, first as a format 3 editable root and then as a format 2 pinned root (the two modes), declares `sha2 = "^1.0"` and `other = "^1.0"`. Registry `sha2` has 1.0.0 and 1.1.0, owns module `sha256`, and `pub fn schema_hash` exists only in 1.1.0. Registry `other` has 1.0.0 and 1.2.0, and both work. The root calls `sha256::schema_hash`. Ordinary `test` passes at the newest versions. `one/sha2` selects `{sha2 1.0.0, other 1.2.0}` and fails at stage `check` with the front end's unresolved-name diagnostic; `one/other` selects `{sha2 1.1.0, other 1.0.0}` and passes; `joint` selects `{sha2 1.0.0, other 1.0.0}` and fails at `check`. All three lock files exist and parse to exactly those selections, and both active locks are byte-identical afterwards.

##### 11.7 Labels and update policy (package D)

- **`require_certified` is not package policy.** `[updates] require_certified` is parsed into a separate `UpdatePolicy`, read only from the consuming root's `Kotowari.toml` (from either endpoint's when the pinned root itself moves). It is never composed with dependency policies, never part of `Policy`, `Policy::digest` or any Ofuda, and is refused in a verifier policy.
- **Which rows.** Classify common names across both complete selections. A changed common pinned package gets a row from `project` on each side. A registry-to-editable or editable-to-registry transition gets an `unchecked` row unless both endpoints can be frozen and replayed; an unavailable earlier editable snapshot is `unchecked`. Introduction and removal are for names absent from the other selection. A requiring root refuses any row that is not `certified_compatible` before install. Test both legs of a transition by applying their preview digests.
- **Selecting a certificate.** Replay every certificate in the pair directory, at most 16, in digest order; more than 16 gives `unchecked` with reason `too many certificates`. Replay recomputes and compares every verifier-derived field: schema, checker, installed toolchain, orientation, both closure ids, baseline, added modules, narrowed functions, decision, break, bases and exact row coverage. None valid gives `unchecked`. All valid certificates must agree, and the label comes from the one with the smallest digest. Two valid certificates with different verdicts fail the preview with `K0211` and reason `conflicting valid verdicts`. Apply recomputes the same result and hashes each row and the policy decision into the v3 proposal.
- An `unchecked` row carries both closure ids, so that the operator can see which pair to certify.

### The table of work packages that was reviewed

| Package | Exclusive ownership | Delivers |
|---|---|---|
| A — Typed comparison | `crates/makoto-front`, `crates/ukehi`, and their tests. Nothing in `crates/kamotsu`. | `FrontOutput.surface` (§2). `ukehi::compatibility(old, new, owners)` returning structural findings, the ordered keyed comparison obligations and their definition context (§3). `ukehi::refutation(goal, bindings)` over the same context (§4). Unit tests in both crates for every row of the §2 table and every row of the §3 table, including negative controls. |
| B — Frozen closures and floors | `crates/ofuda/src/names.rs` (the floor of a range), `crates/kamotsu/src/package/` and `crates/kamotsu/src/sources/` additions for `freeze(directory, subject)` and `project(lock, objects, subject)` returning the §5 closure record with the captured graph, `crates/kamotsu/src/commands/test.rs`, a new `crates/kamotsu/src/bounds.rs`, the `test --bounds` part of `main.rs`, `codes.rs` entries `K0508` to `K0510`, tests `crates/kamotsu/tests/bounds.rs`. | §6 complete, and the closure record of §5 with unit tests for its digest (relocation, a changed transitive pin, a changed edge, an editable path that moved). |
| C — Evidence and command | New `crates/kamotsu/src/compat/`, the `compat` part of `main.rs`, `lib.rs`, `commands/mod.rs`, `codes.rs` entries `K0010`, `K0011`, `K0209` to `K0211`, proof-driver adapters, tests `crates/kamotsu/tests/compat.rs`. | §1, §3 qualification, §4 search and checked refutation, §5 certificate production and replay, §8 records, and `label(old_frozen, new_frozen, cert_dir)` for package D. |
| D — Labels and policy | `crates/kamotsu/src/sources/commands.rs` (proposal), `crates/ofuda/src/policy.rs` and manifest code for `[updates] require_certified`, `codes.rs` entry `K0012`, tests `crates/kamotsu/tests/compat_labels.rs` and the affected `source_updates` and `editable_updates` assertions (schema v3). | §7 complete. |

## The first review as written

Codex Astra, working from the checkout at `df2c92c`.

1. **Blocker · §§3 and 9 — A downstream sealed example can fail after a certified upgrade.** “A stronger proved postcondition preserving old examples yields green.”

   Let `b::pick() -> u8` admit `{0,1}` in OLD and `{1}` in NEW. Both implementations return `1`. Both releases ship `example pick() == 1` and `example pick() != 2`. A client’s own spec file contains `example b::pick() == 0`. Every comparison in the draft passes, yet that client’s example changes from proved to false. This is an observation of the expressed contract. The front end accepts a qualified callee, and even the interpreter allows an actual result to differ from the stated positive example when the contract admits both. Example lowering (`crates/makoto-front/src/items.rs:753`) · Example semantics (`kotowari/02-specification.md:502`) · Interpreter acceptance (`crates/makoto-interp/src/lib.rs:319`)

   **Replacement** — “For an exec function that an external example can name, preserve the legality and polarity of every OLD client-expressible observation. On an OLD-admissible entry and an OLD-legal proposed outcome, establish NEW entry and outcome legality, including shape, and equivalence of the two ensures conjunctions. A proof over all corresponding typed tuples suffices. An expressible closed tuple that replays as an accepted OLD example and a failed NEW example is a break. An unresolved preservation claim is unknown. Add a downstream example absent from both releases of the library. A syntactically stronger guarantee may pass when it preserves these observations.”

2. **Blocker · §§3–5 and 10A/C — The refutation interface loses the source types and can separate replay from the definitions it purports to check.** “Decode the candidate against the regenerated binder types.” Package A delivers “`ukehi::refutation(goal, bindings)` over the same context.”

   A `GoalBinder` holds a logical carrier and a diagnostic string. `u8`, `u64`, `nat` and `int` share one carrier. Arrays, slices and sequences share another. There is a second, independent problem. The current replay adapter takes `Generated` and `Program` separately. It computes the base from `Generated` and the unfolding tables from `Program`. Consider OLD with private `h()=0`, `k()=1`, public `rate()=h()`. NEW swaps the helper values and defines `rate()=k()`. Both rates are zero. An adapter that prints the right NEW call but resolves its `k` through OLD’s table can produce and replay a false red. Matching the printed goal and base digest does not detect that wiring error. Goal binders (`crates/ukehi/src/model.rs:125`) · Carrier erasure (`crates/ukehi/src/render.rs:47`) · Replay preparation (`crates/kamotsu/src/proof_profile.rs:101`)

   **Replacement** — “Generate one comparison object from the two frozen typed programs. It owns the side-qualified combined program, emitted definitions, native unfolding tables, public obligation keys, and the source type, side, role and guard of each binder. Derive the base and the tables from that same program. Refutation and replay take this object and an obligation key. Decode entries in the OLD domain and outcomes in the domain appropriate to the failing rule. Replay the closed antecedents and ordered definedness guards before accepting the negated conclusion. Only a failed public preservation rule or old observation can establish a semantic break. A failed auxiliary transport, private well-formedness or qualification goal yields unknown. Test the helper swap, wrong-side tables, illegal words and false guards.”

3. **Blocker · §§2–3 — An unused exported type can change its set of values without generating a comparison goal.** “Align nominal carriers only after checking their recursively corresponding fields, variants and erased field carriers.” The explicit membership-equivalence rule covers “an exported refinement.”

   OLD defines private `type One = u8 where self == 0;` and exports `pub struct S { pub x: One }`. NEW changes the private predicate to `self <= 1`. The type names, field, declared field type and erased carrier all match. Neither library needs a function taking `S`. An OLD client can prove `lemma only(s: S) ensures s.x == 0 {}`. In NEW the claim is false at `x=1`. Ukehi’s well-formedness of a struct includes the well-formedness of every field, and client lemma parameters and quantifiers range over that set. Struct well-formedness (`crates/ukehi/src/render.rs:180`) · Client quantifier domains (`kotowari/02-specification.md:221`)

   **Replacement** — “For every source-exposed type, including an unused declaration, establish a correspondence in both directions between its OLD and NEW well-formed values. It must preserve equality, accessible projections and constructors. Compute each side’s full well-formedness in its own definition environment, recursively through private and foreign refinements. Identical names, field carriers or public syntax cannot discharge this obligation. An unestablished correspondence yields unknown. A replayed public distinguishing observation can establish incompatible.”

4. **Blocker · §2 — The signature rule permits both a false green and a false red.** “Preserve exact mutable-referent and aggregate element types. Compare predicates of corresponding refinements semantically.” Also, “changed … base type … is structural.”

   Give `A` and `B` identical `u8` predicates as separately declared refinements. Changing `inspect(x: &A)` to `inspect(x: &B)` preserves every logical predicate. A client lending an `A` place now gets a type error because `B` is absent from its refinement ancestry. Likewise, changing `make() -> A` to `make() -> B` breaks `let mut v = make(); takes_a(&mut v);`. In the other direction, changing a unit-returning `inspect(x: &[u8; 2])` to `inspect(x: &[u8])` with identical guarantees preserves every old call. The language explicitly admits that borrow. A changed base-type string is insufficient for red. Actual loan rules (`crates/makoto-front/src/exec.rs:1462`) · Return-type inference (`crates/makoto-front/src/exec.rs:236`) · Language rule (`kotowari/01-language.md:453`)

   **Replacement** — “Compare positional formal slots using the source argument and loan rules. Preserve every previously accepted place type, including shared refinement ancestry, exact mutable loans and array-to-slice borrowing with identical element type. Preserve source type identity where a client can infer a result or field type and use it invariantly. A permutation of parameter spellings within identical slots is an alpha-renaming. A structural type break must identify an OLD typing operation NEW rejects. Otherwise prove the semantic obligations or return unknown.”

5. **Blocker · C0 and §5 — Two implementers can issue opposite verdicts for the same unqualified baseline.** “OLD must qualify in full to serve as baseline” conflicts with “A structural red needs only that both sides pass the front end.” C0 also requires source-specification policy while exempting NEW examples from semantic red.

   Let OLD export `f` and contain an unrelated `assert false`. NEW removes `f`. One reading certifies the removal and another requires `unknown`. The policy ambiguity affects the mandatory `transfer` case. Its policy requires two positive and two negative examples. The cited helper puts *every generated goal ID* in its proved set because its documented precondition is complete replay. Calling it after partial NEW replay counts examples no checker accepted. Filtering declaration goals by `site == None` also pulls in lemma-body conclusions. Policy helper (`crates/kamotsu/src/certify.rs:247`) · Example counting (`crates/ofuda/src/policy.rs:741`) · Goal origin erasure (`crates/ukehi/src/enumerate.rs:103`)

   **Replacement** — “Every certificate requires full OLD admission, applicable OLD policy and an empty OLD ledger. Failure yields unknown before any structural or semantic decision. Both surfaces must type-check and both ledgers must be empty. Structural red additionally requires the recomputed public delta. Semantic red additionally requires NEW definition admission, the specified NEW specification and declaration goals, and the closed public refutation. Mark declaration, body, body-exit and example provenance at enumeration. NEW example quotas and full NEW source-policy qualification are green requirements. A red certificate makes no claim that NEW met them. Never count an unreplayed goal as proved.”

6. **Major · §7 — A requiring root can bypass the certificate policy through two supported source transitions.** “Apply requires `certified_compatible` on every changed common pin under that policy.”

   A format 3 root requires certification and pins `p@1`. Change its declaration to a path checkout named `p` at version 2 with a removed export. Run untargeted `update --preview` and `--apply`. Then switch the declaration to registry `p@2` and repeat. Neither proposal has a *common pin* for `p`. Both can apply without a certificate. The existing command recognizes both transitions and explicitly directs the operator to untargeted reconciliation. Transition classification (`crates/kamotsu/src/sources/commands.rs:1254`) · Editable update dispatch (`crates/kamotsu/src/sources/commands.rs:1316`)

   **Replacement** — “Classify common names across both complete selections. A registry-to-editable or editable-to-registry transition receives an unchecked compatibility row unless both actual endpoints can be independently frozen and replayed. A requiring root refuses an unchecked transition before install. An unavailable historical editable snapshot yields unchecked. Reserve introduction and removal for names absent from the other selection. Bind the transition, label and effective requirement into the v3 proposal. Test both legs by applying their preview digests.”

7. **Major · §§1, 5 and 7 — `--subject` has no canonical registry projection for the most important consumer format.** “For format 2 retain registry and index digest” and “A format 3 pinned projection requires only the pinned subgraph.”

   A maintainer certifies `p` as a standalone format 2 root. The consumer selects the same `p` from format 3. Keeping format 3 after making `p` the root produces an invalid lock because its root must be editable and disjoint from its pins. Projecting a leaf to format 1 instead loses its registry and index, allowing two different index contexts to collapse to one identity. Lock constructors (`crates/kamotsu/src/sources/lock.rs:54`) · Format validation (`crates/kamotsu/src/sources/lock.rs:195`)

   **Replacement** — “Project a pinned subject of either format 2 or format 3 to a validated canonical **format 2** lock. Set `root=NAME` and `root_requirement` to `=` followed by the authenticated subject version. Retain that side’s registry name, index digest, and exactly the reachable pins, versions and authenticated edge tables. Clear editables. Format 1 projects to format 1. Use one implementation for standalone pinned roots, `--subject`, preview and apply. Test format 2 producer against format 3 consumer, independence from an unrelated parent, and rejection after changing only a reachable pin or the index.”

8. **Major · §§5 and 7 — A record can be rehashed with a false report field, and certificate selection has two stopping rules.** Replay “reconstructs the pair, baseline, policy, ordered goals and break.” Preview must “choose the first valid certificate,” yet “conflicting valid verdicts produce `unchecked`.”

   Take a valid green record for a release that adds module `m`. Change `added_modules` to `[]`, recanonicalize, recompute `certHex`, and put the unchanged evidence under the new path. All goal rows still replay. A verifier comparing only the enumerated fields accepts the suppressed collision warning. Separately, first-valid lookup can never discover a conflicting valid record later in digest order. This matters at apply because the existing install boundary authorizes exactly the review hashed immediately before it. Proposal digest and install (`crates/kamotsu/src/sources/commands.rs:1038`)

   **Replacement** — “Recompute and compare every verifier-derived record field, including schema, checker, installed toolchain, orientation, baseline, added modules, decision, break, bases and exact required row coverage. The record’s self-digest checks its bytes. Scan the complete pair directory. No valid verdict or conflicting valid verdicts gives unchecked. If valid candidates agree, select the smallest valid certificate digest. Recompute the same result at apply and hash its row and policy decision into v3. Test a recanonicalized and rehashed `added_modules` edit as well as omitted evidence, a v2 approval and certificate removal.”

9. **Major · §2 — Alias normalization erases a dependency declaration that an old client now needs.** “Preserve … normalized alias target” and “equivalent aliases … pass.”

   Package `q` already depends publicly on `r`, which exports `pub type Word = u32`. OLD `q` exports `pub type Wire = u32`; NEW exports `pub type Wire = r::Word`. The terminal type, closure owners and module sets are identical. A strict client declaring only `q` public and exporting `pub type Packet = q::Wire` now fails `K0009`. Milestone 7 records the owner of a foreign alias *and follows its declaration*. The checkout already tests this exact client pattern. Exposure walk (`crates/kamotsu/src/package/strict.rs:358`) · Strict-client regression (`crates/kamotsu/tests/declared_references.rs:203`)

   **Replacement** — “For each externally nameable transparent alias, retain the owners that the R14 exposure walk requires a strict client to declare publicly when exposing that alias. Require NEW’s owner requirements to be a subset of OLD’s, in addition to comparing the resolved target. A newly required owner is a structural break. Test an unchanged terminal `u32` and unchanged closure membership.”

10. **Major · §§2–3 and 7 — Standalone qualification misses linked consumer failures.** “Compare actual granted/used/reachable sets against policy.” “Report added modules so every consuming root can repeat its collision check.”

    Three small changes distinguish the checks. A library that already grants `io` can add its first private, uncalled function declaring `io`. Its own policy passes, but an old consumer denying `io` fails because the front end checks every linked function. A library requiring one positive example can delete its second positive example. The old tuple still replays, but a consumer requiring two now fails because only examples present in NEW count. Finally, a client can declare `enum color { Red }` and use `color::Red`. Adding an empty module `color` gives every module a unique owner yet makes that expression ambiguous. Capability check (`crates/makoto-front/src/lib.rs:172`) · Root policy scope (`kotowari/05-toolchain.md:391`) · Name ambiguity (`crates/makoto-front/src/body.rs:228`)

    **Replacement** — “Compare the linked effect ceiling OLD clients needed, including all private functions and tests. Preserve consumer-visible source-policy facts, including attained proved example counts, exemptions and contract placement. Account for newly introduced functions when checking a consuming policy. A replayed legacy tuple creates no NEW example record. For the design’s conditional allowance of added modules, name-resolve the actual proposed consumer and check its linked source-policy facts before authorizing certified substitution. A unique module-owner map alone cannot satisfy this condition. Report the pair verdict and the consumer refusal separately.”

11. **Major · §§2–3 — A policy can pass the proposed strength check although the installed toolchain always refuses it.** “Compare resolved package policies by `new.compose(old) == new`” and “Preserve artifact-time requirements as declarations for release verification.”

    Take a releasable package and raise `review_attestations` from zero to one. Nothing in its goals or examples changes. Composition calls the new policy stronger, and compiler and source-example checks can pass. Every release containing that package is now refused before proving. Another example is introducing `allow_unproven_assumptions = true` where the old manifest omitted it, even with an empty actual ledger. Both conditions are decidable from source on this toolchain. Static refusals (`crates/ofuda/src/policy.rs:253`) · Release check for dependencies (`crates/kamotsu/src/release.rs:94`)

    **Replacement** — “Apply `Policy::static_refusals` per owner during baseline and green qualification. A statically unsatisfiable strengthened policy precludes green and yields unknown unless a separately defined structural rule establishes a break. Defer requirements whose outcome actually depends on an artifact, such as successful reproduction. Test a positive attestation threshold and a newly requested unproven-assumption policy.”

12. **Major · §6 — An ordinary update solve has the wrong semantics for a floor solve.** “Other ranged choices use normal newest-first admissible backtracking” and “Preserve starting reviewed pins needed for otherwise-unbound pinned sibling paths.”

    Suppose current `a@1.1` reaches `z@1` by range. At the forced floor, `a@1.0` reaches `z` only through `../z`. A fresh solve forgets the reviewed `z@1` binding. Holding the whole old solution freezes unrelated ranged dependencies. Marking all old names as update targets both releases the path binding and requires even a dependency dropped by `a@1.0` to remain reachable. There is also a false pass: the existing resolver specifically permits an already-held yanked version in circumstances where fresh selection excludes it. A held, yanked `d@1.0` must not qualify the published floor of `^1`. Update reachability rule (`crates/kamotsu/src/sources/registry.rs:323`) · Yank handling (`crates/kamotsu/src/sources/registry.rs:855`) · R7 binding rule (`crates/kamotsu/src/sources/registry.rs:1132`)

    **Replacement** — “Use a bounds solve mode. Each forced direct floor must exist at the exact version as a non-yanked release of the authenticated index, including when the active lock holds it. Hold the pinned root’s version and full pin. When a reached pinned path edge lacks a root range or explicit case pin, constrain its target to its exact reviewed starting version and pin, or fail R7 if none exists. Apply this rule even when the edge appears only after choosing an older candidate. Historical nodes no longer reached impose no constraint. All remaining ranged choices use fresh newest-first backtracking. Add appearing-path, disappearing-dependency and held-yanked-floor tests.”

13. **Major · §6 — A valid format 2 or 3 root can simultaneously require and forbid `--index`.** “For formats 2/3 `--index FILE` is required” and “A root with no registry declaration takes no `--index`.”

    In format 3, `app` can depend only on `../adapter`, while `adapter` has a registry dependency. The root has zero direct ranges and a nonempty registry selection. A format 2 pinned root can likewise have only a reviewed sibling path. Both commands have contradictory flag requirements. A fresh zero-floor solve can also change the closure despite having no floor to force. Finally, calling the existing `test::run` on the control directory reloads its active selection, even if a different case lock was just persisted. Editable graph capture (`crates/kamotsu/src/package/graph.rs:385`) · Ordinary test entry (`crates/kamotsu/src/commands/test.rs:12`)

    **Replacement** — “Count direct registry declarations on the captured root manifest. With zero, take no index, replay the unchanged active selection in its original format if present, persist it as the joint lock, and check and test once. A lockless all-path root records null. With one or more ranges, require a valid starting selection and matching index. For each solved case, verify the selected floor versions and pins, persist the canonical lock, and pass the graph reconstructed from that lock and the frozen editable buffers directly to linked compilation. Run the interpreter on the returned verified package. Assert that the compiled selection digest equals the reported case digest, including on the Norito missing-symbol path.”

14. **Major · §6 — Two individual floor locks can overwrite each other.** “Use `target/kamotsu/bounds/v1/<runHex>/{one/<name>,joint}/Kamotsu.sources.lock`.”

    `Foo` and `foo` are distinct legal registry package names. Give them distinct module names and direct ranges in one root. On a case-insensitive volume, `one/Foo` and `one/foo` are the same directory. The second case either overwrites the first tested lock or cannot persist its own. The index uses case-sensitive package keys. Package-name grammar (`crates/ofuda/src/names.rs:64`) · Index keys (`crates/kamotsu/src/sources/registry.rs:194`)

    **Replacement** — “Use lowercase hex of the package name’s exact ASCII bytes as the individual case directory component. Report the original name and actual path. Publish lock bytes atomically and reuse an existing case file only if its bytes match. Keep both active lockfiles out of the case-writing path. Test two case-distinct package names with different single-floor selections.”

15. **Major · §10 — The four packages cannot build and test their assigned interfaces independently.** “Exclusive ownership of the files listed.” A must test “every row of the §2 table,” B owns a new root-level `bounds.rs`, C owns `lib.rs`, and D delivers “§7 complete.”

    B needs module registration before C starts. D needs update argument parsing and `--cert-dir` propagation through `main.rs`, which its assignment omits. A cannot distinguish two identical `FrontOutput` values whose manifests have different grants, public edges or resolved policies. Those facts live in Kamotsu. All four packages are also assigned the same reference, notes, help, explanation and decision files. Reserving decision numbers does not resolve file ownership. Crate registration (`crates/kamotsu/src/lib.rs:28`) · Update dispatch (`crates/kamotsu/src/main.rs:387`) · Front-end output (`crates/makoto-front/src/lib.rs:108`) · Package facts (`crates/kamotsu/src/package.rs:36`)

    **Replacement** — “A owns typed-language comparison, obligation provenance and the comparison/refutation interface. B owns frozen per-owner graph facts, the bounds solver adapter, module registration and bounds dispatch. C merges package and language deltas and owns qualification and replay. D owns update dispatch, `--cert-dir` propagation, policy and proposal integration. Assign named sections of shared code files and a single final documentation integrator. Each phase must compile and run its own tests from its stated merge base. Gate delivery on the row 8 fixtures and independent replay before expanding counterexample-search heuristics.”

The parsed-comparator arithmetic holds up under the draft’s stated definition of an explicitly declared inclusive stable floor. The rule that a cache hit or digest alone grants no verdict also matches the checkout’s replay boundary. This was a read-only, offline review of `df2c92c`; I did not run the proposed milestone tests.

**Fix first:** **1**, because the strongest advertised verdict already has a downstream counterexample; **2**, because independent replay must establish the intended proposition; and **3**, because the current obligation list can omit an observable type change entirely.

## The second review as written

Claude Opus, working separately from the same checkout, without the first review.

Findings are ordered most serious first. Paths are relative to the repository root.

#### 1. Blocker: §3/§10, the interface between A and C (definition context and obligation identity) is undefined

**Contract:** "`ukehi::compatibility(old, new, owners)` returning structural findings, the ordered keyed comparison obligations and their definition context (§3). `ukehi::refutation(goal, bindings)` over the same context." / "Use the existing regenerated-base replay path." / §5 "enums as `[qualifiedType,variant]`".

**Scenario:** Nothing stops A from returning a bespoke `CompatContext`. C then has to produce bases and goal digests. The only existing path is `ukehi::emit(p: &Program, obs: &Obligations)` (`crates/ukehi/src/emit.rs:136`). It takes its definitions from `defs::defs_text(p)` over one `Program`'s types and spec functions (`crates/ukehi/src/defs.rs:118-158`) and its unfolding table from `DefinitionBodies::from_program(p)` (`crates/ukehi/src/unfold.rs:40-74`). `native_proof::check` accepts evidence only when `cert.base`, `cert.id` and `cert.goal` equal the regenerated values (`crates/kamotsu/src/native_proof/mod.rs:437-530`).

With a bespoke context, C has two options. It can change the native path, which §10 forbids. Or it can compute digests some other way, which creates a new and untrusted base: a "certificate" that the existing replay path never checked.

Obligation IDs are parsed as `<module>::<item>#s<site>.<class>.<n>` or `#d.` (`crates/ukehi/src/proofs.rs:135-142`, `model.rs:151`). `emit` turns them into goal names. `Class` has exactly 15 members (`model.rs:11-27`). The contract gives comparison and refutation goals no ID grammar and no class. A and C will each invent one, and the names generated for the old and new sides can collide after mangling. `qualifiedType` might be OLD's name, NEW's name or the aligned carrier's, so C's decoder and A's goal binders can disagree on every enum and struct witness.

**Replacement:**
> A delivers `pub struct ukehi::compat::Context { pub program: makoto_core::Program, pub obligations: ukehi::Obligations }`. `program` is proof-only. It contains every type, constant and specification function of either side that a compared entry reaches, private and foreign included. Exec functions and lemmas appear as signatures only. There are no exec bodies, tests or examples. Each original module of side S is renamed `compat_<s>_<k>`, where `s` is `old` or `new` and `k` is the module's index in the sorted list of that side's module names. Comparison obligation IDs are `<renamed module>::<item>#c<n>.<class>.<m>` and refutation IDs `#r<n>.<class>.<m>`. Here `<n>` is the entry's position in the sorted key list and `<class>` is an existing class: `precondition` for `PreOld ⇒ PreNew`, `postcondition` for the outcome implication, `spec_wf` for domain inclusion and unfolded equality, `refinement` for refinement membership, `example` for an old sealed example. C computes every base and goal digest only with `ukehi::emit(&ctx.program, &ctx.obligations)` and replays only through `native_proof::check`. `ukehi::refutation` returns a `Context` whose `program` is byte-identical to the comparison program. In bindings, `qualifiedType` is the OLD declaration's `owner/module::name`.

#### 2. Blocker: §2 "Grants and policy" and the other manifest-level facts belong to no package

**Contract:** A: "`crates/makoto-front`, `crates/ukehi`, and their tests. Nothing in `crates/kamotsu`." C delivers "§1, §3 qualification, §4 …, §5 …, §8" and does not list §2. §2: "A newly granted `(owner,capability)`, enlarged callable effect set, removed public dependency promise, or disabled strict opt-in is structural. Compare resolved package policies by `new.compose(old) == new` …" / "Report added modules … Owned modules (`crates/kamotsu/src/package/graph.rs:256`)" / "A kind change is a structural break."

**Scenario:** None of these facts is visible to makoto-front or ukehi:
- Granted capabilities come from the manifest (`Package::granted`, `crates/kamotsu/src/package.rs:124-126`).
- The package policy is `Policy::package(manifest, kotowari)` (`package.rs:159-161`).
- The strict opt-in is `[package] strict_dependencies`, and public edges are `visibility = "public"` declarations.
- Module ownership is computed in `graph.rs`, and the exposure walk is kamotsu's `package/strict.rs:214-237`.

`ukehi::compatibility(old,new,owners)` receives only owners.

So version 1.1 can add `[capabilities] io = true`, set `allow_unproven_assumptions` differently, drop `strict_dependencies`, or move a module to another owner. If A compares only typed declarations and C believes §2 is A's, every one of those passes as green: a wrong `compatible`. The §9 row "widened effect/grant and weakened policy" has no owner.

**Replacement (add to C's row):**
> C owns the manifest-level rows of §2, in `crates/kamotsu/src/compat/surface.rs`: package kind, granted capabilities per owner, resolved package policy, `strict_dependencies`, `visibility = "public"` edges, module ownership and added modules. A owns only facts derivable from `FrontOutput` and Core: names, access, types, construction, constants, callables and per-callable effects. `ukehi::compatibility` takes `owners: BTreeMap<String, String>` (module to package) for each side and returns typed findings keyed `(owner,module,name,kind)`. C merges both lists in key order, keying manifest findings `(owner,"",fact,"manifest")`.

#### 3. Major (wrong `compatible`): §2/§3 define "semantic equality" per item, so an unchanged declaration skips its obligations even when something it references changed

**Contract:** "Discard spans, comments and declaration ordinals from semantic equality." / "Private helper names alone are implementation details." The only transitive rule is in the specification-function row: "Follow changed private or foreign callees even when the public body text is identical." The design itself says "For a changed contract it generates ordinary obligations" (`docs/design/kamotsu-package-management.md:191`).

**Scenario:**
```text
// OLD m.spec.mkt
type Inner = u8 where self <= 10;          // private
pub struct S { pub v: Inner }
pub fn get() -> Inner;
// NEW: only `type Inner = u8 where self <= 20;`, and get's body returns 15
```
`Ty::Refined(TypeId)` is nominal (`crates/makoto-core/src/ty.rs:135`). So `S` and `get` normalize identically on both sides: field `v: Inner`, result `Inner`. `Inner` is a private helper, so it is not in the compared surface. An implementer who generates §3 obligations only for "changed" entries emits none. A client that proved `S.v <= 10` or `get() <= 10` breaks, and the contract permits `compatible`. Exec contracts that call private spec functions, lemmas over them and transparent aliases behave the same way.

**Replacement:**
> Generate the §3 obligations for every compared entry. An entry may be skipped only if its normalized typed declaration, and the normalized declarations of its whole transitive closure, are equal after side renaming. The closure is every type, refinement predicate, alias target, constant value, specification-function body and callee the entry reaches, private and foreign included. "Changed contract" in the design means a difference in that closure. The report lists each skipped entry with the closure digest that justified the skip.

#### 4. Major (wrong `compatible`): §2/§3 leave the direction of refinement comparison undefined

**Contract:** "Compare predicates of corresponding refinements semantically." / "For an exported refinement usable in both directions, prove equivalent membership on its common base."

**Scenario:** `pub type Small = u8 where self <= 10; pub struct S { pub x: Small }`.
- NEW `<= 20` breaks a client that relied on `s.x <= 10`.
- NEW `<= 5` breaks a client literal `S { x: 7 }`.

An implementer who reads "semantically" covariantly (new ⇒ old, as for results) certifies `<= 5`. One who reads it contravariantly certifies `<= 20`. "Usable in both directions" is undefined for a public refinement, which every client can both construct and consume, so the equivalence sentence need never fire.

**Replacement:**
> A refinement type that is publicly nameable, or is reachable from a public field, an element of a public aggregate, a mutable referent or a public constant's type, requires `∀v: base. wf(v) ⇒ (predOld(v) ⇔ predNew(v))`. A refinement reached only through callable parameters is covered by `PreOld ⇒ PreNew`. One reached only through results and final referents is covered by the outcome implication. There is no other one-directional refinement comparison.

#### 5. Major (wrong `compatible`): §2 compares only the "observable" constant value

**Contract:** "Changed observable constant value/type … is structural." / "Normalize … constant trees by typed value."

**Scenario:**
```text
pub struct Key { id: u8 }                   // private field
pub const K: Key = Key { id: 1 };
pub spec fn id_of(k: Key) -> u8 { k.id }    // public, unfoldable
// NEW: pub const K: Key = Key { id: 2 };
```
A client proves `id_of(K) == 1` by unfolding. If "observable" means public fields, `K` compares equal and the pair is green.

**Replacement:**
> Compare the complete evaluated value of every public constant, private fields included, after field-name remapping. A difference in a publicly readable part (a path of public fields or elements) is a structural break. A difference only in private parts, or across a hidden representation change, is `unknown`.

#### 6. Major (certificates that never match): §5 closure, §1 `--subject` and §7 preview; the closure binds consumer-local lock metadata, and the consumer cannot certify its proposed pair

**Contract:** "`source_lock` is the canonical selection digest, projected as above for pinned subjects" / §1 "For format 2 retain registry and index digest" / "It lets a maintainer issue exactly the certificate a consumer’s preview will replay."

**Scenario:** `SourceLock::digest()` hashes the whole canonical lock (`crates/kamotsu/src/sources/lock.rs:166-168`), including `RegistrySelection.index_digest` and the registry name (`lock.rs:13-21`) and the lock format.

A maintainer runs `compat --from rel-1.0/.sources --to rel-1.1/.sources --subject sha2` at index I_m. A consumer previews `update sha2` at index I_c ≠ I_m, because anything else was published in between. The projected closures differ only in `index_digest`, so the `<oldHex>/<newHex>` directory never matches and the label is always `unchecked`. The same happens when the release sidecar is format 1 and the consumer's lock is format 2 with identical pins.

The consumer cannot repair this by running `compat` itself. The proposed selection exists only in memory inside `proposal` (`crates/kamotsu/src/sources/commands.rs:836-896`), and `compat --to` accepts only directories.

Every node already carries `version`, `pin`, `source`, `policy`, `modules` and `edges`. Those identify the pinned subgraph completely. `source_lock` adds only the index and the lock format, neither of which affects what is compiled.

**Replacement:**
> The closure record is `{root,kind,version,nodes}`. It contains no lock digest, index digest, registry name or lock format. Two projections of the same pinned subgraph have the same closure ID whatever lock format or index produced them. For every changed common package, `update --preview` writes a pinned control directory for each endpoint under `<CONTROL>/target/kamotsu/compat/v1/proposed/<proposalHex>/<name>/{old,new}`: a format 1 lock of the projected subgraph and its authenticated objects. Its record gives the exact `kamotsu compat --from … --to … --subject NAME` command that would certify the pair.

#### 7. Major (wrong `incompatible`): §2/§3 treat private sealed contracts and their examples as public commitments

**Contract:** "Include the binary entry, every old sealed example and its target." / "Retain deleted old examples as obligations. A deleted observed target is a structural removal."

**Scenario:** A spec file may declare a private contract. Visibility only has to match the body (`crates/makoto-front/src/items.rs:377`). `lower_example` does not check the target's visibility (`items.rs:753-766`), and example policy applies "per public exec function" (`kotowari/02-specification.md` §10.2).
```text
// OLD bank.spec.mkt
fn clamp(x: u8) -> u8 ensures result <= 10;
example clamp(20) == 10;
```
- If NEW inlines and deletes `clamp`, the contract calls it a structural removal and returns `incompatible`, although no client can name `clamp`.
- If NEW changes `clamp` to return 9, the retained example gives a semantic red.

**Replacement:**
> Replay an old sealed example only when its target is publicly nameable in OLD, or is the binary entry. Examples of private targets belong to each side's ordinary qualification and are never comparison obligations. Deleting or changing a private target is not a break.

#### 8. Major (wrong `incompatible`, policy semantics): §7 puts `require_certified` inside the package `Policy`, so §2 compares and composes it as if clients depended on it

**Contract:** "Add package-policy key `[updates] require_certified = true` in `Kotowari.toml`, default false, composed by OR. Omit false from canonical policy output …" with §2 "Compare resolved package policies by `new.compose(old) == new` for retained owners. Weakening breaks compatibility."

**Scenario:** Library `L 1.0` sets `require_certified = true` for its own development, and `L 1.1` removes it. Then `new.compose(old)` gives `true ≠ new`, which is "weakening", so the pair is certified incompatible, although §7 says only the consuming root's update policy is ever applied.

The key would also be accepted in verifier policies, whose allowed tables are listed at `crates/ofuda/src/policy.rs:292`, and when true it would enter every Ofuda's `package_policy.digest`.

The same rule misfires on `kernels`. Moving from `Some({k_old})` to `Some({k_new})` after a toolchain change composes to `Some(∅)` (`policy.rs:183-187`) and is reported as weakening, although NEW is no less strict.

**Replacement:**
> `[updates] require_certified` is parsed into a separate `UpdatePolicy`, read only from the consuming root's `Kotowari.toml` (from either endpoint's when the pinned root itself moves). It is never composed with dependency policies, never part of `Policy`, `Policy::digest` or any Ofuda, and is refused in verifier policies. §2 compares `Policy` field by field. `minimum_stage`, the example minima, `families`, `empty_ledger`, `verified_dependencies`, `public_contracts_in_spec_files`, `sequential_only` and `capabilities` are compared by the composition rule. `kernels`, `reviewers` and `rebuild` are recorded but are not compatibility facts.

#### 9. Major (trust): §10 lets A edit the trusted front end and goal generation with no fence, and §4 needs an unowned interpreter change

**Contract:** "A — … `crates/makoto-front`, `crates/ukehi`, and their tests." / "Keep native translation, wire interpretation and `kernel.mkt` unchanged." / §4 "The interpreter may suggest candidates using its current/old/result environments."

**Scenario:** A generalizes the carrier and well-formedness helpers in `crates/ukehi/src/render.rs` for side-qualified carriers. Because A owns the tests, it regenerates `crates/ukehi/tests/golden/*/goals.txt`. Every ordinary goal digest moves, every proof lock goes stale, and what a native certificate establishes changes silently. AGENTS.md treats the front end and goal translation as trusted and requires the acceptance fixtures and `libraries/norito` to be rerun when they change.

A makoto-front lowering change also changes the regenerated canonical Core of the embedded `kernel.mkt`. The interpreter accepts that checker only against `AUDITED_CORE_DIGEST` (`crates/kamotsu/src/native_proof/kernel.rs:11-23`), so after such a change every native proof fails.

The interpreter environments §4 cites are `pub(crate)` (`crates/makoto-interp/src/spec_eval.rs:37,77`). No package owns makoto-interp, so the interpreter guidance requires an unowned edit to the trusted interpreter.

**Replacement:**
> A adds code only in new modules, `crates/makoto-front/src/surface.rs` and `crates/ukehi/src/compat/`, plus the `surface` field and its construction in `assemble`. For every existing input, ordinary `enumerate` and `emit` output, `RULE_VERSION`, Core and diagnostics stay byte-identical:
> - `crates/ukehi/tests/golden/` is unchanged.
> - The canonical Core of `kernel.mkt` still matches `AUDITED_CORE_DIGEST`, with that constant unedited.
> - The seven acceptance fixtures and `libraries/norito` give the same obligation IDs and goal digests as at `df2c92c`.
>
> No package edits `crates/makoto-interp`. Search uses only its public API (`Interpreter::run_function`, `run_examples`). The comparison interpretation's identity is `kamotsu-r15/1`. Its tests run with Lean and elan absent from `PATH`.

#### 10. Major: §3 rule C0 and §5 red coverage are ambiguous, including whether NEW's policy applies to a red

**Contract:** "Regenerate both ordinary goal lists, admit definitions, … require an empty ledger and apply compiler and source-specification policy." / "For a semantic red, require of NEW exactly its *specification-level* obligations" / "A structural red needs only that both sides pass the front end." / §5 "Red covers the baseline and exactly the break’s prerequisites and refutation, or its recomputed structural delta."

**Scenario:** `pick_replays_old_observation` deletes `example pick() == 0` from NEW. The default source-specification policy requires one positive and one negative example per public exec function (`crates/ofuda/src/policy.rs:123-130`). `source_specification_reasons` also treats every regenerated obligation as proved (`crates/kamotsu/src/certify.rs:248-262`), which is false when NEW's body and example obligations were deliberately not required. Implementer X applies NEW's policy to a semantic red and answers `unknown` for an acceptance case. Implementer Y does not.

For a structural red, "covers the baseline" can mean OLD's full proof rows, which C0 says are not needed, or only the baseline digest.

When several breaks exist, nothing says which one the certificate records. Two runs on identical inputs can therefore issue certificates with different digests.

**Replacement:**
> - **Semantic red.** OLD qualifies in full: goals, admission, empty ledger, compiler and source-specification policy. NEW passes the front end, definition admission and termination, has an empty ledger and proves its specification-level obligations. NEW's compiler and source-specification policies are not applied.
> - **Structural red.** Both sides pass the front end. No proofs and no proof rows are required, and the certificate's `baseline` field is still the baseline digest.
> - **Rows.** Green certificates hold every `old`, `new` and `comparison` row. Semantic red certificates hold all `old` rows, NEW's specification-level rows and the break's refutation rows.
> - **Several breaks.** The certificate records the first: structural before semantic, then §2 key order, then obligation order.

#### 11. Major: §6 does not say how R7 reviewed bindings and held pins enter a fresh solve, and a floor that reaches a new path-only edge can never pass

**Contract:** "Run one fresh solve per direct range … with its floor as an exact operator constraint … Preserve starting reviewed pins needed for otherwise-unbound pinned sibling paths. Refuse a newly unbound path."

**Scenario:** `Registry::resolve(root, request, locked, update, pins, read)` (`crates/kamotsu/src/sources/registry.rs:253-345`) can hold a package in only two ways:
- Put it in `locked` and leave it out of `update`. Its candidates are then exactly the locked version (`registry.rs:855-875`).
- Name it in `update`. It must then be reached, or resolution fails with "update target … is not reached" (`registry.rs:333-340`).

Which siblings are "needed" depends on the graph the floor case selects, and that is known only after solving.
- Implementer X passes the whole starting lock as `locked` with `update` set to the direct names. Every transitive package stays at its newest locked version, so the solve is not fresh, and a floor whose own range excludes a locked transitive version fails spuriously.
- Implementer Y passes an empty `locked`. Every path-only sibling is then unbound (`registry.rs:1134-1149`), and every case of a library with a path-only edge is refused.

The text allows both.

"Refuse a newly unbound path" has no remedy. Milestone 6's acceptance says "`--pin` binds it", but `test --bounds` takes no `--pin`. A floor that reaches a path-only edge absent from the starting lock therefore never passes, which blocks publication of that range for good.

**Replacement:**
> Each case calls `Registry::resolve` with:
> - `pins`: the case's floors plus every `--pin`;
> - `locked`: the starting lock's entries for the root (format 2) and for packages that the starting lock reaches only through path declarations of pinned packages;
> - `update`: empty.
>
> Every other package is chosen fresh by newest-first admissible backtracking. A case that reaches a path-only package with no starting binding fails with K0509 and names `--pin NAME=VERSION`. `test --bounds` accepts repeated `--pin NAME=VERSION`. The pins are part of `runHex` and apply to every case.

#### 12. Major: §6 contradicts itself about `--index`, the zero-range case and whose declarations count

**Contract:** "Use the root’s **direct registry declarations**." / "For formats 2/3 `--index FILE` is required … A root with no registry declaration takes no `--index`." / "With zero ranges, run joint once; an all-path editable root records null selection, an exact-catalog root retains format 1."

**Scenario:** A format 3 editable root `app` declares only `lib = { path = "../lib" }`, and the editable member `lib` declares `sha2 = "^1.0"`. `app` has no direct registry declaration, so it "takes no `--index`". Its lock is format 3, so `--index` "is required". The two rules contradict each other.

- Without an index, the joint "fresh solve" cannot re-solve `sha2`.
- With one, the zero-floor joint case selects `sha2` newest-first and compiles a selection that differs from the active lock, while still being reported as the zero-floor run.

**Replacement:**
> Floors come from the registry declarations of the root package only. An editable member is tested when it is itself the root. `--index` is required exactly when the frozen graph contains any registry declaration. If the active lock has a registry selection, the index's registry and digest must match it. With zero floors, the joint case compiles the active selection unchanged, without resolving, and records the active lock bytes.

#### 13. Major: §10 file ownership overlaps and has gaps, and B's interface has no signature

**Contract:** B owns "`codes.rs` entries `K0508` to `K0510`", C owns "`codes.rs` entries `K0010`…" and D owns "`codes.rs` entry `K0012`". C owns "`lib.rs`". B owns "a new `crates/kamotsu/src/bounds.rs`, the `test --bounds` part of `main.rs`". "Documentation is part of each package …: `kotowari/05-toolchain.md`, `crates/kamotsu/NOTES.md`, the `HELP` text in `main.rs`, `kamotsu explain` for each new code, and decisions in `kotowari/DECISIONS.md`." B's `freeze`/`project` return "the §5 closure record with the captured graph".

**Scenario:** "Exclusive ownership" is contradicted, or simply missing, in several places:
- `codes.rs` is shared by B, C and D.
- `main.rs` is shared by B and C. D needs `--cert-dir` on `update`, whose flags are parsed at `crates/kamotsu/src/main.rs:318-358`, but D owns no part of `main.rs`.
- B must add `pub mod bounds;` beside `crates/kamotsu/src/lib.rs:28-45`, but C owns `lib.rs`.
- The `explain` texts live in `crates/kamotsu/src/commands/explain.rs` (lines 5 and 78), which nobody owns.

A and B run in parallel, and both edit `05-toolchain.md`, `NOTES.md` and `DECISIONS.md`. D's `label(old_frozen, new_frozen, cert_dir)` consumes B's type, which has no Rust signature.

**Replacement:**
> Shared files are append-only. Each package writes in its own delimited block:
> - `codes.rs` and `commands/explain.rs`.
> - `main.rs`: each package adds its own flags, dispatch arm and HELP lines; D adds `--cert-dir` for `update`.
> - `lib.rs`: B adds `pub mod bounds;`, C adds `pub mod compat;`.
> - The three documents: each package appends its own section.
>
> B's first change defines, in `crates/kamotsu/src/package/frozen.rs`:
> - `pub struct Frozen { pub closure: ClosureRecord, pub id: Digest, pub graph: CapturedGraph }`
> - `pub fn freeze(dir: &Path, subject: Option<&str>) -> Result<Frozen, Diagnostics>`
> - `pub fn project(lock: &SourceLock, objects: &Path, subject: &str) -> Result<Frozen, Diagnostics>`
>
> C and D use only these.

#### 14. Minor: §7 candidate selection contradicts itself and is unbounded

**Contract:** "Replay candidates in certificate-digest order and choose the first valid certificate. Missing, invalid, unsupported or conflicting valid verdicts produce `unchecked`".

**Scenario:** The pair directory holds a valid green certificate and a valid red one. "First valid" picks whichever digest sorts first, while "conflicting" requires replaying all of them. Two valid opposite verdicts mean the checker is unsound, and that should not be hidden as an ordinary `unchecked`. Anyone who can write into the certificate directory can also make a preview replay thousands of certificates, and each replay compiles both worlds.

**Replacement:**
> Replay every certificate in the pair directory, at most 16, in digest order. If there are more, the label is `unchecked` with reason `too many certificates`. All valid certificates must agree, and their common verdict gives the label. Two valid certificates with different verdicts fail the preview with K0211 `conflicting valid verdicts`.

#### 15. Minor: §6 lock writes and the outcome of a yanked floor

**Contract:** "persist the lock before compiling. Use `target/kamotsu/bounds/v1/<runHex>/…`" / "Preserve authentication, yank handling".

**Scenario:** Two concurrent runs on identical inputs share a `runHex` and race on the same files. A floor `^1.0` whose `1.0.0` is yanked fails as "unsatisfiable" (K0509), because `candidates` drops yanked versions of unlocked names (`registry.rs:857-860`). A reader expects K0508. The test "absent/yanked floor" gives no expected outcome.

**Replacement:**
> Write each lock to a temporary file and rename it into place. If the target exists, it must be byte-identical; otherwise fail with K0509. A yanked floor fails its case at stage `floor` with K0508, reason `floor X is yanked`. An absent floor fails the same way, reason `floor X is not in the index`.

#### 16. Minor: §5/§10 closure-digest tests have no expected outcomes, and path edges carry manifest text

**Contract:** "unit tests for its digest (relocation, a changed transitive pin, a changed edge, an editable path that moved)" / "decoded edge map" / "Editable absolute paths … are excluded."

**Scenario:** `DependencyRequest::Path(String)` stores the manifest's path text (`crates/kamotsu/src/package/graph.rs:87-90`). Moving an editable package and respelling its `path = …` changes the edge map, and therefore the closure ID, although identical bytes are compiled. The contract does not say whether "an editable path that moved" should change the digest.

**Replacement:**
> Path edges are encoded in the closure as `["path", targetName]`, without path text. Relocating the whole tree, or moving an editable package with identical bytes, leaves the closure ID unchanged. A changed transitive pin, or a changed edge (target, kind, registry or range), changes it.

#### 17. Minor: §9 `norito_sha2_floor_matrix` can be read as two different fixtures

**Contract:** "Build a small Norito registry fixture calling `sha256::schema_hash`, present only in SHA-2 `1.1.0`; declare `^1.0` … Parse and assert all three retained locks in both modes. The checked-in example supplies the call and uses a path manifest."

**Scenario:** In the real libraries, `sha256::schema_hash` belongs to `norito` and calls `sha2::finished` (`docs/design/kamotsu-package-management.md:432`). The example's `main.mkt:16` calls it through a path dependency on norito.

If the fixture keeps that shape, the bad floor is norito's declaration of `sha2`. That is transitive, so §6's root-only floors never test it, and the specified "SHA-2-only" case does not exist. If instead the root declares `sha2` directly, the fixture works. "Both modes" is undefined: it could mean human and JSON output, or format 2 and format 3.

**Replacement:**
> The root (first a format 3 editable root, then the same package as a format 2 pinned root; these are the two modes) declares `sha2 = "^1.0"` and `other = "^1.0"`. Registry `sha2` has 1.0.0 and 1.1.0. It owns module `sha256`, and `pub fn schema_hash` exists only in 1.1.0. Registry `other` has 1.0.0 and 1.2.0, and both work. The root calls `sha256::schema_hash` as `examples/norito/src/main.mkt:16` does. Ordinary `test` passes at the newest versions.
>
> | Case | Selection | Expected |
> |---|---|---|
> | `one/sha2` | `{sha2 1.0.0, other 1.2.0}` | fails at stage `check` with the front end's unresolved-name diagnostic |
> | `one/other` | `{sha2 1.1.0, other 1.0.0}` | passes |
> | `joint` | `{sha2 1.0.0, other 1.0.0}` | fails at `check` |
>
> All three lock files exist and parse to exactly those selections, and both active locks are byte-identical afterwards.

#### Sections that hold up

- The §6 floor table is correct for every form the pinned `semver` parser accepts: caret, tilde, exact, `>=`, numeric wildcards, prerelease exclusion, and taking the conjunction's maximum when it matches the whole range.
- `compat` performs no resolution or acquisition.
- The v3 proposal digest covers the labels, and its tag change makes every v2 approval fail (`commands.rs:1064-1066`). Apply recomputes before the existing guarded install.
- The new diagnostic codes do not collide with `codes.rs`.
- The §4 shape of a closed refutation with no hypotheses is sound, provided it is emitted in the finding 1 context.

#### The three findings to fix first

1. **Finding 1:** the A–C definition context, obligation IDs and binding names. Without them C cannot replay through the existing path, and nothing can be built.
2. **Finding 2:** the unowned manifest-level comparison (grants, policy, strict opt-in, ownership, kind). Today it silently yields a wrong `compatible`.
3. **Finding 3:** the per-item skip rule, together with findings 4 and 5, which share the root cause of under-specifying what `compatible` must compare. These are the remaining routes to a wrong `compatible`.

Next in line: finding 6 (with the closure as written, maintainer certificates never label a consumer's preview), then findings 9 and 8.
