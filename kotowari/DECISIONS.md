# Decision log

Each entry: the decision, the alternative rejected, and why. Entries marked **(outline)**
depart from the founding outline. Entries marked **(owner)** record an instruction from the
project owner.

## Naming and scope

- **D-01 (owner, 2026-12-01). Torii is not part of Makoto.** Torii is Iroha's API gateway.
  The release gate is not a separately named tool: it is `kamotsu verify` applying Kotowari
  policy to an Ofuda. A deployment system may run that verification at its own boundary.
- **D-02 (outline). Kura and Musubi are not used either.** Both are existing Iroha components
  (block storage; the Kotodama package manager). Neither a registry nor a linker of our own
  exists in 0.1, so no replacement name is needed yet. → open question Q-1.
- **D-03 (owner, 2026-12-01). Follow the Kotodama verification practice.** Chapter 07 records
  the correspondence and the convergence plan.
- **D-04. The specification is `kotowari/`; the bootstrap is one narrow profile.** Rejected:
  specifying only what 0.1 implements (loses the design), or implementing a wide subset
  shallowly (a weakly checked feature is worse than an absent one).
- **D-35. Certify source libraries at Core.** Recheck every consumer with its transitive
  dependencies linked from pinned source. Makoto callers discharge preconditions and obey
  exclusive borrowing. A native library export would additionally require an external
  caller model and a digest-bound ABI.

## The claim

- **D-05 (outline). The guarantee is stated in two layers, with its trusted base.** "If it
  compiles it is proven" is retired: checking precedes proof, an omitted obligation would
  make a false claim look green, and a reproducible miscompilation is still a miscompilation.
  G-Core is stated per **package-defined** function, of normal termination, fault freedom,
  observed assertions, confinement of writes and output, and well-formed
  contract-satisfying outputs. Console intrinsics are not quantified over on their own —
  their records exist in every program, called or not — but are covered as transitions of
  the executions that invoke them, their effect charged to the invoking function.
- **D-06 (outline). Bootstrap tool output never says "validated" of a trusted step.** The
  outline's sample build log ("Native code generated and validated", "Executable linked and
  validated") overstates stage S0.
- **D-07 (outline). `verified_codegen = true` fails on every bootstrap build**, so the
  outline's sample manifest fails as written. A gate that approximates is not a gate.

## Proof architecture

- **D-08. Saniwa is a restricted replay driver around the Lean 4 kernel.** Rejected: a
  bespoke kernel (a new logic before the first verified loop); an SMT solver as final
  authority (success does not show the solver got the right formula or a valid derivation).
- **D-09. Evidence is a closed proof-term DAG (appendix A2); Saniwa runs no producer code.**
  Base constants and the evidence's own auxiliary declarations are different node kinds, so
  evidence cannot introduce or shadow a name; auxiliaries are safe definitions and theorems
  only; Saniwa supplies the goal as the constant it looked up itself — never a statement from
  the evidence, and never the *type* of the goal's definition; references are screened
  against the permitted base **before** kernel admission, because an axiom audit afterwards
  is too late to guarantee that replay never ran native evaluation — and the screen follows
  everything the kernel can inspect (theorem and opaque bodies, constructors, recursor
  rules, projection structures), not only what the evidence spells out. Everything in the
  evidence must be reachable from the proof. Rejected: re-elaborating proof scripts inside
  the gate, which executes untrusted tactic code and makes verdicts depend on the
  elaborator.
- **D-10. No native-evaluation axioms.** Bit-vector decision procedures that certify by
  compiled evaluation are usable for discovery only. Cost: bit-level proofs are built from
  lemmas until a kernel-checkable certificate adapter exists.
- **D-11. Ukehi's generator is trusted in the bootstrap; removing it (S1) precedes every
  large language extension.**
- **D-12. Goals are propositions of the full logic, not of a fixed first-order fragment.**
  Kotodama's certificate logic is adopted as a fragment and producer route (ch. 07 §4.2),
  not as the ceiling: induction, recursive spec functions, sequences and bit-level reasoning
  do not fit it.
- **D-13. Words are bounded mathematical integers in the logic; bitwise operators are
  functions of that integer defined through bit-vectors.** Rejected: bit-vectors as the
  canonical word. Measured on the bootstrap kernel: linear arithmetic proves the midpoint
  bounds directly over bounded integers and fails on the bit-vector formulation.
- **D-14. Trusted definitions are built by a closed emitter in an assumption-free
  environment, with no package-supplied text.** Names come from an injective reserved-name
  encoding; no source text is interpolated as syntax of the logic; under three fixed frontend
  options (`autoImplicit := false`, `linter.unusedVariables := false`,
  `maxRecDepth := 4096`) every remaining elaboration diagnostic is a rejection. A recursive spec function
  is total on its whole carrier — its entire body sits behind a domain guard made of the
  complete `wf` of its parameters and its `requires`, decided structurally where an instance
  exists and classically otherwise, with the carrier default outside — and is admitted only
  by the fixed termination procedure, which proves the *raw* source decrease before deriving
  the well-founded rank from it (a natural-number rank alone accepts decreases the source
  judgment forbids). The rendering keeps every syntactic self-call under its source guards
  — inside a recursive spec function a `let` is emitted in place, a match scrutinee and the
  endpoints of a bounded quantifier are bound once, and `&&`, `||`, `==>` and binder guards
  are dependent conditionals — so that a justified definition is admitted. Its written
  `requires` must be quantifier-free in 0.1. Rejected: using a source `requires` as a
  hypothesis of the definition (a definition valid only under it need not terminate on the
  raw carrier).
- **D-52. The descent of every syntactic self-call of a recursive spec function is an
  ordinary `termination` goal**, one per call, stated from typed Core in the call's
  evaluation context and replayed by Saniwa — in addition to admission of the emitted
  definition by the fixed procedure. Rejected: relying on the rendering alone to make the
  kernel toolchain's termination obligations coincide with the source edges, or a silent
  trusted admission check. Twice a rendering erased a strict self-call (in an unused `let`,
  in the scrutinee of a wildcard-only match) and admitted a definition whose source
  evaluation diverges; a kernel-checked goal per source edge makes soundness independent
  of every future rendering subtlety, and it is how recursive executable functions and
  lemmas are already treated. In 0.1 a self-call may not occur inside the arguments of
  another self-call, in the measure or in a `requires` clause.
- **D-15. Proof scripts are source and are committed; evidence is derived; search is never
  part of verification.**
- **D-36. Axioms and assumptions are hypotheses of goals, never axioms of the logic.** A
  generated axiom could be `False` and would corrupt the environment every goal is stated
  over. As hypotheses they cannot — but then the kernel's axiom set no longer shows the
  dependence (a proof of `P → P` uses no axiom). So dependence is computed from the source,
  conservatively by item, and the ledger lists every `axiom` and `assume` in the package
  whether used or not; a release requires it to be empty.
- **D-37. One canonical goal per obligation; joins by guarded single assignment.** A verifier
  compares regenerated goals exactly, so an implementation may not choose its own goal, even
  a stronger one. Facts are bound to variable versions from one item-wide allocator; after a
  branch, the disjunction of the entry conditions of the arms that complete normally is
  recorded (so an arm that returns is excluded), a changed variable gets a join version with
  one guarded equation per incoming normal edge, and branch facts — nested join facts
  included — are exported under their arm's entry condition. The entry condition suffices
  as the guard: the arm that was entered is the one that completed. Rejected: a union of predecessor facts at a join
  (it can prove `false` after an ordinary `if`), and "any technique, at least as strong"
  (it defeats exact regeneration).
- **D-38. Loop invariants and measures are statements about the pre-head state.** Recording
  the measure after the condition has run lets a head that modifies the measured variable
  certify an infinite loop. The modified set is everything assigned, bound, moved, written
  back or used as a destination anywhere in head or body.
- **D-41. A well-formedness fact follows the obligation that establishes it.** `wf` is never
  assumed of a constructed or returned value before its `refinement` obligations; callees
  owe output well-formedness at every return; typed binders range over well-formed values
  for both quantifiers. Rejected: "`wf` for every initialized local" as a blanket fact, which
  can discharge the very obligation that should establish it.
- **D-42. Core has no implicit exit, and an unreachable statement is an error.** A function
  with no `Return` at which to check `ensures` could promise `false`.

- **D-44. A bounds check is its own Core statement.** `BoundsCheck` binds a checked index;
  `Load` and `Assign` cannot fault. Rejected: bounds checks inside the projections of a
  store, which let the right-hand side's effects run before the fault (`a[1] = { print…; 0 }`
  would print and then fault) and left three consumers to agree on an order none of them
  could see.
- **D-45. Every literal in the logic is ascribed its carrier.** The kernel toolchain
  elaborates a closed numeral at its natural-number type, where `0 - 1 = 0` is provable; a
  goal emitted without ascriptions would be a different, and sometimes false-made-true,
  proposition. Likewise `none`, empty lists and constructors.
- **D-46. Obligation identity is local: item, statement site or declaration, class,
  ordinal** — `m::f#s<site>.<class>.<n>` and `m::f#d.<class>.<n>`, examples as
  `m::@example<k>`. An item-wide ordinal would renumber every later obligation when one is
  inserted, and with it every proof script and lock entry. A goal's digest covers its
  right-hand-side proposition only — not its name or number — so identical propositions at
  different sites have equal digests and distinct ids.
- **D-47. Generated names put numbers before the identifier**: `x<k>_<name>`,
  `x<k>s<d>_<name>` for a shadowed binding, `t<n>_<k>`, `b<id>_<name>`, `w<depth>`,
  `cr<site>`, `cw<site>_<j>`. A local records its origin (source binding with shadow
  discriminator, or numbered temporary), never a free-form name, so a user's `_t3` cannot
  collide with a temporary and the encoding is injective whatever an identifier contains.
  Call results are named after their site, so two calls never share a symbol.
- **D-48. The replay base is the pinned import closure of the goals module**: kernel
  library, prelude, the pinned termination-support module, definitions, goals — and nothing
  else of the proof library. Its digest covers the whole ordered goal list, so evidence is
  bound to the exact package state, not only to the selected goal. The kernel's identity in
  it — and in the Ofuda — is the tool-domain digest of the installed distribution's file
  inventory; the release-archive checksum is a separate provisioning pin, so that two
  producers cannot pick different identities for one installation.
- **D-49. Kernel work is budgeted per admission, on a fresh worker.** The pinned kernel
  exposes no count of consumed work, so a pooled budget cannot be implemented faithfully;
  each admission gets `min(2·10⁸, ⌊2·10⁹ / m⌋)` native interrupt checks. Rejected: reading
  the allocation counter across admissions, which measures something else.
- **D-50. The printer's bytes are specified.** Operands are printed atomic (parenthesized),
  one hypothesis per line, list-built conjunctions nest right, nothing is inlined or
  folded except a constant shift count, and a specification `let` is rendered by
  substitution (the logic has no evaluation order). Golden output ships as conformance
  fixtures.
- **D-51. Refinement coercions are explicit in Core; constants are the front end's.** Every
  change of scalar refinement is a `Coerce` node, in executable and in specification code,
  and owes the missing predicates base to outermost. A constant declaration raises **no
  proof obligation**: the front end evaluates the initializer at compile time with the
  executable semantics of its operators and rejects, as compile-time errors, a reached
  domain failure and every refinement predicate met during evaluation that is false —
  including the element of a zero-length repeat and a field a projection discards; such
  predicates are quantifier-free, so on closed values evaluation decides them. `ConstDef`
  is informational, and a use is the evaluated literal tree followed by an ordinary
  coercion where a refined type is expected. Rejected: keeping the unfolded initializer as
  a specification expression that raises declaration obligations (specification
  expressions cannot say executable division, casts or wrapping arithmetic, so the
  initializer would need a second operator vocabulary); and a constant-reference operand
  with a separate list of checks (a second mechanism for what evaluation already decides).
  Callable summaries — lemma calls included —
  require the actuals' `wf` at their complete types, and a spec function owes the `wf` of
  an aggregate result. Rejected: checking only top-level refined or `nat` positions, which
  let a negative element enter a `Seq<nat>` through `push` and reach a lemma.

## Language

- **D-16. Call-scoped, whole-root loans in 0.1** (references only as parameters). Rejected for
  now: lifetimes, returned or stored references, element and subslice borrows. The full
  language keeps Rust-style borrows, modelled by prophecies; 0.1 is the special case with no
  observable prophecy. Loans are taken at call entry, and exclusion covers every nested
  sub-expression of the argument list. Forwarding a reference parameter is written as a
  borrow (`&r`, `&mut r`), since a bare `r` denotes the referent's value.
- **D-17. No write-set effects.** `&mut` in a signature already is the write permission and
  ownership already gives the frame; a second notation could only disagree with the first.
- **D-39. Mutable referents are invariant in their type, refinements included.** Lending a
  `Percentage` place as `&mut u8` would let the callee store 255 and the caller keep
  believing the refinement. Shared loans may be weakened. A whole slice cannot be assigned
  through `&mut [T]`, so a slice's length is preserved by construction.
- **D-18 (outline). Every default operator is exact or an obligation; information loss is
  spelled with `%`** (`+% -% *% <<% as%`). `as` is value-preserving and `<<` may not shift
  bits out — both stricter than Rust.
- **D-43. Executable and specification division are different operators.** Exec `/` `%`
  truncate; spec `/` `%` are Euclidean; they have distinct identities in Core and in the
  logic and are never rewritten into each other without a proved side condition.
- **D-19 (outline). Total by default; the `terminates` clause is dropped.** Termination is a
  judgment, not an effect; non-terminating code is a future `partial fn`.
- **D-20 (outline). Quantifier syntax `forall |i in a..b| P`**, replacing `forall i in a..b: P`,
  which is ambiguous next to typed binders. An endpoint ends at the first same-depth `,` or
  single `|`.
- **D-21. Contract clauses are brace-less**: a complete expression, parsed with struct
  literals disallowed in undelimited position, ended by the next clause keyword, `{` or `;`.
  Rejected: braces around every clause — unambiguous but noisy, and unlike the outline and
  its prior art.
- **D-22. Implicit lifting to `int` in specifications**, operand by operand; sequence element
  types stay explicit. Rejected: an explicit `math(x)` projection at every use.
- **D-23. Specification types are `int` and `nat`**, lower-case like the machine types.
- **D-24. Specifications are checked for well-definedness** though total in the logic, by a
  compositional judgment: a contract must never be provable from an arbitrary default value.
  Carriers have defaults; no rule infers that a source type is inhabited.
- **D-25. No `unsafe`.** Unproved things are items with identities in an assumption ledger.
  0.1 has only `axiom` and `assume`; the ledger lists every one of them, used or not, and no
  release admits a non-empty ledger (D-36).
- **D-26. `main` has no precondition.**

## Specification quality

- **D-27. Sealed interfaces: contracts for public functions live in `.spec.mkt`, whose digest
  covers every spec definition they use.**
- **D-28. `example` items are kernel-checked evidence against the contract** — positive
  (admitted) and negative (forbidden) — replacing "try to refute the precondition" heuristics
  with positive witnesses. Both signs first owe a legal, well-formed, shape-preserving full
  observation; the negation of a negative example encloses the postcondition only. Policy is
  per public exec function; a function with a singleton outcome carrier is exempt from
  negative examples and recorded as safety-and-totality-only. Rejected: any numeric
  spec-quality score.
- **D-29. Policy belongs to the verifier.** Acceptance requires the bootstrap floor, the
  recomputed package policy and the verifier's policy all to pass; a publisher's policy file
  can add requirements but cannot grant itself authority.

## Toolchain

- **D-30. One Makoto Core** feeds the interpreter, Ukehi and the back end. They share a
  representation and can still interpret it differently; differential testing covers that.
- **D-31. Restricted C11 through the system compiler for one target.** Rejected: LLVM as a
  library (not needed for a bootstrap), a Cranelift-style generator, a bespoke native emitter.
- **D-32. Ofuda is strict canonical JSON with detached signatures and domain-separated
  digests.** Rejected for the bootstrap: deterministic CBOR — equally sound, less inspectable
  by the humans and agents who will read certificates first. The byte grammar is complete and
  comes with conformance vectors. Norito is the intended encoding once it exists in Makoto.
- **D-33. Release builds must be byte-reproducible, and verification rebuilds.** Core, goal
  list and executable are reproducible from sources and toolchain; the Ofuda additionally
  from the selected evidence bytes.
- **D-40. The rebuild recipe is selected by the verifier's toolchain, never taken from the
  Ofuda.** A publisher-recorded "exact invocation" would be a command the verifier runs on
  the publisher's say-so, and would not pin the SDK, linker or startup code anyway.
- **D-34. 0.1 has no dependencies.** Local path dependencies head the next milestone,
  together with library packages (D-35). The codec acceptance package uses separate modules.
  Rejected for 0.1: a two-package acceptance test, which would bring dependency resolution
  and closure-wide verification into the first slice.

- **D-53. The bootstrap names its build by what it was built from.** The toolchain build
  digest is over the toolchain's source inventory and the compiler version, because the
  bootstrap compiler's own binaries are not byte-reproducible across hosts and profiles.
  Consequence, accepted: any toolchain source change makes every committed lock stale.
- **D-54. A release never rewrites a source file.** A stale proof script that is accepted
  again keeps its recorded goal digest during `build --release`; only `prove` rewrites it.
  Rejected: updating the header in the release, which would certify bytes other than those
  left on disk.
- **D-55. `--locked` compares before proving.** The regenerated lock, with the proof each
  obligation is about to be attempted with, is compared first, so a stale lock is refused
  quickly and is never mistaken for a proof failure.
- **D-56. A verifier whose native tools differ from the recorded ones refuses.** It cannot
  tell an edited record from a different host. *Source-proof replay passed* is reserved for
  a verifier with no native tool environment at all.
- **D-57. A release is published by one atomic rename** of a symbolic link to a directory
  named by the Ofuda digest, so a failed release never damages an earlier one.
- **D-58. A producer stopped by the host watchdog is `inconclusive`.** A wall-clock bound
  exists only to protect the host; it must never turn a slow valid proof into an open
  obligation with reason `no_evidence`.
- **D-59. The producer sandbox's guarantee is stated as measured** (ch. 00 §4.3): what
  hostile scripts were shown unable to do, and what the profile does not enforce. The
  sandbox protects the host; soundness never rests on it.
- **D-60. Constants are order-independent.** They are evaluated on demand with cycle
  detection, rather than in declaration order.
- **D-61. Literal inference is local to one expression.** Rejected for 0.1: inference across
  statements, which would make a literal's type depend on later code.
- **D-62. Checking in the interpreter never changes execution.** A contract violation is
  recorded and the run continues, so a checked run and an unchecked run have the same
  outcome and output — erasure, made observable.
- **D-63. Slice lengths are facts of the rules, not invariants to restate.** A `&mut` slice
  keeps its length across a call, at a loop cut and in the outcome an `ensures` clause is
  checked against.
- **D-64. A lock always lists every obligation.** `prove --item` updates entries of an
  existing lock and never creates a partial one.
- **D-65. Proof acceptance is part of compilation.** The compiler requires an empty
  assumption ledger and accepted evidence for every obligation of the complete linked
  program before checking succeeds, code is emitted or the program runs. Ordinary
  compilation can produce evidence automatically and leaves the package lock untouched.
  Release adds reproducible artifacts, policy and independent verification.

- **D-66. Inspect the compiler's dependency graph.** `plan` and `why` read the same
  snapshots and dependency declarations that drive source linking. `why` counts paths
  through shared libraries using the workspace's existing `num-bigint` crate. A small
  graph of repeated diamonds can exceed a 64-bit count. Arbitrary precision gives the
  exact answer while allowing the default output to show a bounded sample.

- **D-67. Use the Rust `semver` crate for registry requirements.** Ofuda uses its
  range parser and matcher for both registry resolution and independent verification
  of the selected graph. The package version grammar remains three decimal
  components fitting in `u32`. The dependency has no required transitive crates.

- **D-68. Run package generators with the Wasmi interpreter.** A content-pinned
  WebAssembly module receives only the byte buffers of declared inputs and the
  names of declared outputs. Kamotsu supplies two file operations and bounds
  guest memory, execution fuel and output size. The runtime uses integer-only
  WebAssembly and a fixed import table. The lock pins Wasmi and its decoder.
  Kamotsu uses the safe descriptor-relative filesystem APIs from `rustix` to
  open package inputs and publish generated files under the chosen package.

- **D-69. A local replacement is total or refused.** Within one root a package name
  selects one node, so `--replace NAME=DIR` substitutes that node on every declaration or
  the command refuses before compiling. The graph is traversed again through the
  replacement manifests and pruned before any check, so a replacement that the final graph
  no longer reaches is unused even when the unreplaced graph names it. A pinned root
  acquires nothing: every surviving declaration must select a replacement or a locked pin
  whose version it admits. The plan binds each replacement's name, displaced source
  identity (or `absent`) and new source identity, so a replaced plan never equals the
  unreplaced one. Replaced graphs are never locked or published. A replaced build is
  recorded as the latest attempt but never becomes the comparison baseline; the simpler
  alternative to keeping a separate replaced history.

- **D-70. One approval digest per command.** `--expect-plan` compares a digest of the
  source plan digest and the identities of the native recipe and the Lean kernel, with an
  explicit null for a tool the command never runs. Two digest kinds on the command line
  (source and resolved) invited approving the wrong one; a single kind with the tools in
  the record makes the wrong class a mismatch that names the class it belongs to. A
  required identity that cannot be measured leaves the plan incomplete instead of null.
  The native recipe measurement is kept for the process, so the command builds with the
  identities it approved. The kernel measurement is kept for the process too, so the
  gate and the proof run hold the same value; D-80 adds the check after the run.

- **D-71. Plan records are recomputed, never trusted.** `plan --emit` writes every value
  both digests are computed from. A record supplied with `--plan-file` names changed
  inputs only after its own recomputed approval digest equals the approved digest, so a
  stale or edited record cannot vouch for another plan. Without a record, a successful
  build of the root in its advisory build history serves the same purpose.

- **D-72. `plan` measures tools only on request.** On arm64 macOS a debug toolchain
  measures the native recipe in about 2 s and the Lean kernel in about 8 s, against about
  0.01 s for the rest of `plan`. `plan` therefore measures with `--resolve-tools`, and
  whenever `--emit` or `--expect-plan` needs an identity. An executing command with
  `--expect-plan` always measures what its class requires.

- **D-73. Host settings are named, not hashed.** Cache locations, producer jobs and the
  witness store budget come from the environment and are shown by `plan` as settings
  outside the plan. None enters a digest because none can change a verdict; a shared
  witness store can change evidence bytes, and the documentation says so. Inputs that can
  change native bytes outside the recipe are listed as open gaps in ch. 05 §2.3 rather
  than silently accepted. `MAKOTO_BLST_PREFIX` and the fixed OpenSSL path of checked host
  builds were the first two; D-79 binds them.

- **D-74. Check a release generation before reusing it.** The Ofuda digest names a
  generation. On a repeated publication Kamotsu compares the installed tree with
  the freshly reproduced tree, including evidence, source sidecars and executable
  bits. An identical tree stays in place for readers. A difference refuses the
  publication and identifies the generation and first differing path. To retry,
  remove the divergent generation. Successful publication reports the generation's
  immutable path alongside the public link. A switch retains its immediate
  predecessor for readers and removes older generations.

- **D-75. Preserve the meaning of a sibling path in a registry solve.** A path
  declares where the dependency lived in the author's checkout. Binding its target
  requires a reviewed lock entry held on this command, a registry range in the root
  manifest, the root's own identity, or an operator's exact `--pin NAME=VERSION`.
  An unbound path stops the solve at the declaring version. Updating the target
  releases its held entry. Each operator pin must belong to the final selection at
  its exact version. Locks and dependency explanations retain the original path.

- **D-76. Keep registry release identities permanent.** Each package name retains
  its origin, and each published version retains its revision and tracked-file
  digest. For fetch and update, `--previous-index OLD` authenticates OLD against
  the lock digest and checks the entire earlier snapshot before acquisition. With
  the lock alone, Kamotsu reports how many locked records it checked and that the
  history of unselected versions was not checked.

- **D-77. Bind registry notices to the snapshot.** Yanks govern new selections.
  Advisory text travels with the release record and changes the snapshot digest.
  Audit reports both kinds of notice for a locked root. An update preview shows
  both selections against the same snapshot so its proposal captures the notices
  available at review time.

- **D-78. Choose among admissible verified manifests.** An unavailable candidate
  leaves resolution indeterminate until its objects can be acquired. Failed
  authentication refuses the record. For authenticated candidates, a foreign
  toolchain, a binary in a library position, or a module ownership conflict can
  cause backtracking. Fetch and update report the bypassed versions and reasons.
  Update proposals bind that list and identify downgrades relative to the lock.

- **D-79. A checked build binds its host libraries by content.** The `native` identity
  of the checked classes (`build`, `test --native`) holds, for OpenSSL and blst, a digest
  of the headers a build may read and the digest of each static archive it links. The
  need is read from identifier tokens of the module sources, because approval precedes
  the front end; it can name a library the program does not link and cannot miss one.
  The measurement is kept for the process, the build links verified copies in its
  private stage, and after approval nothing more is measured. A library that cannot be
  found leaves the plan incomplete. Three alternatives were rejected. Recording the
  supplying directory in the identity: the same bytes under two prefixes would be two
  approvals although the build links copies, and the task of an approval is to bind
  bytes. Keeping the dynamic link: the executable would load whatever file the install
  name selects at launch, so the measured bytes would not be the bytes that run.
  Deciding the need from Core: that requires the front end, which a refusal must
  precede. Plans without these operations keep their digests: the entry is absent when
  empty. A process that plans several roots gives each the libraries of its own needs
  alone. Still open: the SDK headers of the host runtime beyond the prelude's, the
  compiler runtime archive the driver links, and the files OpenSSL reads when the
  executable runs, namely its configuration file and the default trust store (ch. 05
  §2.3). Today no command reaches the
  checked host build of such a program (`U0006` refuses it before any native step), so
  the binding acts on plans and refusals and the build path is exercised by the
  back-end component tests.

- **D-80. An approved proof run inventories the kernel again.** The limit was recorded
  as "the kernel is measured twice", and the proposed fix was to compare the kernel
  identity the run recorded with the approved one. That comparison cannot fail: Saniwa
  inventories the installation once per process and accepts only the pinned
  distribution digest, so both records are one value. Counterexample: a file added
  under the installation after the gate passes is executed by the run, the Ofuda
  records the pinned digest, and the comparison passes. Instead a command that passed
  `--expect-plan` and ran Lean takes a fresh inventory at the canonical directory it
  executed, after its last use of Lean, and refuses with `K0007` unless that inventory
  and the run's record both equal the approved kernel. The check precedes the lock, the
  native build and publication, and a refusal withdraws the receipt of the replay base
  the run built. Such a command elaborates its replay base afresh and keeps no copy of
  it, as a release does. A copy cached by an earlier run was compiled under that run's
  one inventory, and a copy published before the second inventory would be trusted by a
  later run if this one were killed before it could refuse. Publishing the copy only
  after the second inventory was rejected: it leaves the first of those two open. The
  cost is one elaboration per approved command. Saniwa issues the receipt when
  elaboration ends, whether or not a copy is kept. The run does not need it: its proof
  processes get their imports from the base it holds, and the receipt authorizes only
  opening a base from disk. Withholding it from a command that keeps no copy would end
  the receipts listed below as left open; that changes Saniwa and is a follow-up. The
  receipt is named by the base's manifest, which lists the digests of the compiled
  modules: a withdrawal also covers a copy with the same manifest that a command without
  approval cached, and a later run that elaborates the same base issues the receipt
  again. A run whose replay base cannot be prepared takes no second inventory and writes
  no lock and no generation. Only `build` and `build --release` record build history,
  and they record a refused run too. Running Lean from an immutable snapshot of the
  installation would also close the remaining window (a change undone before the second
  inventory) and was rejected for now: it copies 2.5 GB per command where clones are
  unavailable. Left open: a command without approval, other than a release, keeps and
  reuses its base under one inventory; a receipt outlives a process killed before its
  second inventory, a withdrawal that fails and a preparation that fails after
  elaboration ended, and under it a command without approval reuses a cached copy with
  the same manifest, while no Kamotsu command opens the working directory a killed
  process leaves and `saniwa check` opens it only when it is supplied; the evidence
  cache may keep proof bytes a refused run produced, and every use replays them. The
  approved kernel is held in a process-wide slot. That is sound while a process runs one
  gated command, which the command line guarantees (`--expect-plan` is refused with
  `--workspace`); command-owned state is a follow-up. The qualification changes the
  installation when the gate reports approval. It shows that such a change is refused
  before the lock is written and before a generation is published, and it does not show
  that the inventory follows the last replay, which the call sites fix.

- **D-81. A replacement's path declarations select catalog siblings in a pinned root.**
  A pinned graph resolves `NAME = { path = "../NAME" }` inside its logical catalog and
  refuses every other path when it is locked. A replacement's manifest is not in the
  lock, so the same check now runs on each path declaration reached through one, and a
  refusal names the manifest, the field and the path as written. Resolving such an edge
  by name alone, as before, let `foo = { path = "../bar" }` select the pinned `foo`.

- **D-82. A published generation has fixed modes.** Publication sets 0755 on directories
  and on files with an execute bit and 0644 on every other file, under the writer lock
  and before the generation is compared or installed. A staged file with a second hard
  link is refused, since the change would reach the other name. The comparison with an
  existing generation is unchanged (types, execute and search bits, bytes). Requiring
  equal permission bits was rejected: a read or write bit says nothing about the bytes,
  and the rule would refuse generations an earlier Kamotsu published under umask 002.
  A generation published under a umask that removes a search bit from directories (077,
  027) does differ under the existing comparison. It is refused with a diagnostic that
  names the permission difference, the recovery is the usual one, and it is never
  rewritten. The modes are set through descriptors: each entry is opened below its
  parent directory without following a link, and its type, link count and mode are read
  and changed on that descriptor. A change by path would follow a link that took an
  entry's place after the inspection and would reach a file outside the stage. A release
  creates its stage root itself with mode 0700 and holds a descriptor of it from then
  on; the walk starts there, and both inventories must be of that directory, so a stage
  path that leads elsewhere when publication starts is refused before a mode changes. A
  directory gets its mode after its entries: the mode bits keep other users out of the
  root until the entries below it have modes that only their owner can change. One
  descriptor is open per level of the tree. The inventory read after the change must
  pass the rules of the first and show the published mode on every entry. An entry that
  cannot be read, staged or existing, is reported as that error with its path, not as a
  generation that holds other bytes. Limits: a staged entry that its owner cannot open
  for reading is refused, where a change by path would have repaired it. An
  access-control list inherited from the scratch directory can admit another user to a
  root with mode 0700. The descriptors guard the mode change and nothing else: staging
  writes, both inventories and the installation name the stage by path, so a user who
  can write the release's scratch directory under `target/kamotsu` can still change what
  is staged, inventoried or installed, as before this decision. `publish` without a held
  descriptor, which no command calls, opens the root at its path and relies on the
  caller's control of the stage.

- **D-83. A test that lacks its tools is ignored or fails; it does not pass.** The
  qualifications that need the Xcode tools or the pinned Lean are `#[ignore]`d with the
  requirement as the reason and begin by failing when the tool is absent. A default run
  reports them as ignored, a named run (`-- --ignored`) on a host without the tool
  fails, and each test target checks both properties of its own qualifications. The
  package-test workflow runs those targets without asking for the ignored tests: its
  hosted runner does not resolve recipe `cc-macos-arm64/1` (the one run that asked
  failed with "unrecognized Apple clang resource directory"), so there the native
  qualifications are reported as ignored. An opt-in variable that turns a silent
  skip into a failure was rejected: with the variable unset, an arm64 macOS host
  without Xcode would still report a pass. The older `require_tools!` skips in other
  test targets remain and are listed as a follow-up.

## Open questions for the project owner

- **Q-1. Names** for the registry and the linker driver, now that Kura and Musubi are known
  to be Iroha's. (The release gate needs none: it is `kamotsu verify`.)
- **Q-2. Report format.** `kamotsu prove --report` writes the provisional schema
  `makoto.proof_report.v0`, shaped like `iroha.proof_report.v1`. Whether the shared schema
  should gain a subject kind and statuses for Makoto packages, or the two stay siblings.
- **Q-3. Examples as a release requirement.** The default policy requires one positive and
  one negative example per public exec function. This is a real authoring cost; it is also
  the only mechanical evidence that a specification is not empty.
- **Q-4. Sharing code with Iroha.** Whether the first-order certificate route should depend
  on `kotodama_verify` and `formal/lean/Kotodama` in place, or those should move to a
  repository both projects depend on.
- **Q-5. Buying back automation.** Ten obligations of the acceptance suite needed committed
  proof scripts (ch. 06 §6). Each is within reach of a portfolio extension — case splits on
  combined guards, commuted word lemmas, list equations, a fixed induction scheme for
  recursive spec functions. Whether to extend the baseline portfolio (a new portfolio
  version, every lock stale) or to treat scripts as the normal home of such proofs.
