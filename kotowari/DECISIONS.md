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
  large language extension.** Amended by D-164 (owner): the 0.2 services profile comes
  first, at S0. S1 then formalises the 0.2 Core and precedes every later extension.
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
  On Unix, Ofuda uses the same APIs to list, read and write evidence through
  the opened bundle directory without following links to individual objects.
  Saniwa uses the same Unix dependency for nonblocking, no-follow opens so
  a replacement link or FIFO cannot redirect or stall a verifier file read.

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
  builds were the first two; D-79 binds them, and D-159 to D-162 settle the three that
  D-79 left open.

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
  alone. Three inputs were left open here: the SDK headers of the host runtime beyond
  the prelude's (bound by D-161), the compiler runtime archive the driver links (removed
  by D-162), and the files OpenSSL reads when the executable runs (its configuration
  file, closed by D-159; the default trust store, stated by D-160). Today no command
  reaches the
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
  native build and publication, and a refusal withdraws a receipt held for a base with
  the contents of the one the run built. Such a command elaborates its replay base
  afresh and keeps no copy of it, as a release does. A copy cached by an earlier run was
  compiled under that run's one inventory, and a copy published before the second
  inventory would be trusted by a later run if this one were killed before it could
  refuse. Publishing the copy only after the second inventory was rejected: it leaves the
  first of those two open. The cost is one elaboration per approved command. Such a
  command and a release also get no receipt for their base (`Base::build_generated_live`).
  The run does not need one: its proof processes get their imports from the base it
  holds, and a receipt authorizes only opening a base from disk. So a process killed
  before its second inventory, a withdrawal that fails and a preparation that fails
  after elaboration leave no receipt of that run. Saniwa's other builders still issue
  one, because `saniwa check` opens the directory they return. A receipt is named by the
  base's manifest, which lists the digests of the compiled modules, so a copy with the
  same manifest that a command without approval cached holds one; a refusal withdraws it
  and says whether one was held, and a later command that caches the same base issues it
  again. A run whose replay base cannot be prepared takes no second inventory and writes
  no lock and no generation. Only `build` and `build --release` record build history,
  and they record a refused run too. Running Lean from an immutable snapshot of the
  installation would also close the remaining window (a change undone before the second
  inventory) and was rejected for now: it copies 2.5 GB per command where clones are
  unavailable. Left open: a command without approval, other than a release and `verify`,
  keeps and reuses its base under one inventory, and an approved run withdraws the
  receipt of such a copy only when it refuses and the withdrawal succeeds;
  the evidence cache may keep proof bytes a refused run produced, and every use replays
  them. The approved kernel is held in a process-wide slot. That is sound while a
  process runs one gated command, which the command line guarantees (`--expect-plan` is
  refused with `--workspace`); command-owned state is a follow-up. The qualification
  changes the installation when the gate reports approval. It shows that such a change
  is refused before the lock is written and before a generation is published, and it
  does not show that the inventory follows the last replay, which the call sites fix.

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
  without Xcode would still report a pass. Every Kamotsu test target follows the rule:
  the `require_tools!` macro and the tests that printed `SKIP` and returned are gone. A
  test that needs both Lean and the Xcode tools names both and fails when either is
  absent; the host-operation tests name Homebrew OpenSSL 3 and the static blst archive
  the same way. The Xcode tools count as present when recipe `cc-macos-arm64/1` resolves,
  which is what a build asks, and a refusal is reported with the recipe's reason: a host
  can hold Xcode's clang and still be refused. A test that had a portable part and a
  tool-dependent part is two tests, so the portable assertions run on every host. No
  substitution remains: `tests/native_proofs.rs` released a library in place of the
  executable on a host without the Xcode tools and reported it under the same test name,
  and each of its eight release tests is now a library release that runs on every host
  beside an executable release that is a qualification, both named for their artifact and
  both checking in the Ofuda which one was released; one test that printed its artifact
  was rejected, because a pass under one name would still mean either artifact, and the
  library release, which no host with Xcode ran, was refused for the codec example.

- **D-84. Fix the releasable set before the search.** `update` releases exactly the
  named packages, each a pin of the starting lock. Every other reached pin keeps its
  registry, version, origin, commit and tracked-tree digest, and a pin leaves the lock
  only when no selected manifest declares it. Candidate manifests, search order and
  `--pin` cannot enlarge the set, so naming more packages never moves a package nobody
  named. A named package that the proposed selection drops is refused, because the
  result would not contain what the operator asked to update.

- **D-85. Report a held package that blocks a target.** When a target's newer release
  needs a held package to move, the update keeps the held package. Kamotsu takes an
  admissible intermediate release, or refuses when the target could only stay at its
  locked release. The report names the release not taken, the held package and version
  and the declaration that needs it to move. A block arises when the held package
  fails the accumulated ranges while the index offers a release that satisfies them,
  or when only declarations of held, non-root manifests exclude the newer release of
  the target. A range in the root manifest is the root's own request. It excludes
  releases but never blocks an update.

- **D-86. Distinguish three reasons for a release not taken.** A newer release is
  excluded by a range, bypassed after authentication under R8, or yanked. A release
  whose branch fails only through R8 rejections, its own or deeper ones, is bypassed,
  because no range, pin or named package admits it. Any range conflict or held
  release on the branch makes it excluded. Refusals and update previews label each
  reason. The fetch record keeps its existing `bypassed` list so that fetch output
  and digests stay unchanged. Update proposals keep the R8 bypasses in `bypassed` and
  list range exclusions in `excluded`.

- **D-87. Version update proposals as `makoto.source-update.v2`.** The proposal sorts
  the named packages and reports a per-target outcome along with the introduced and
  dropped packages. Kamotsu says that nothing would change only when the proposed lock
  has the same bytes as the starting lock. A new index snapshot with unchanged versions
  is a change, and the preview shows both index digests. A digest reviewed under v1 no
  longer applies, and `--apply` still recomputes the proposal and compares it with the
  starting lock before it writes.

- **D-88. Name every request in a registry conflict.** When requests for one package
  disagree about the registry, the report lists each request with its declaring
  manifest, registry, range or path, and its route from the root. During resolution
  each request also gives its line and column.
  Kamotsu keeps collecting declarations from the other bound packages before it
  reports, so both parent orders give the same list. A foreign request in the root
  manifest or in a held release refuses the resolution. A foreign request in an
  authenticated candidate bypasses that candidate under R8, and an older candidate
  may be selected.

- **D-89. Observe references where access is decided.** R14 (ch. 05 §3.2) reads
  what the front end resolved, not Core, which has erased aliases and inlined
  constants. `Env::check_access`, through which every item path and `use` passes,
  records each allowed occurrence once by its span and target, including
  resolutions run quietly for type probing and lazy definitions forced again.
  The loader contributes the root's `mod` items. The record is kept apart from the
  module edges, spec dependencies and interface uses, so the cycle check, interface
  digests and Core of every package are unchanged, and nothing the checker decides
  reads it.

- **D-90. Judge each package in its own compilation.** A library is compiled once
  against its own closure and again inside every consumer. Its references are
  judged only in the first, so an occurrence counts once however many roots link
  it. Ownership comes from `[library] modules` and a binary root's own source
  modules; a library's compiler-supplied entry belongs to the library.

- **D-91. Report one finding per rule, module and target package.** A module that
  names one undeclared package twenty times has one problem and one remedy. The
  diagnostic shows the first occurrence by logical path and position, and a note
  gives the number of distinct occurrences. An exposure occurrence is a written
  name in the package and the foreign item it leads to, so two public declarations
  reaching the same item through one private alias count once.

- **D-92. Finish the graph before refusing on R14.** Enforcement records the
  findings of each strict package and continues; the run is refused when the root
  is reached, with every strict package's findings rendered against logical paths
  (`dependencies/<package>/…`). An ordinary failure later in the graph is reported
  with the findings gathered so far. An all-strict enforcement run and a
  measurement of the same graph therefore report the same findings.

- **D-93. Record foreign aliases, and follow them.** An item of another package is
  recorded with its owner and not opened. An alias of another package is that
  package's item: a release that redefines it changes P's public surface, so its
  owner must be public. It is also its target, so the traversal follows it,
  keeping it in the route, and the target's owner must be public as well. The
  traversal opens P's own types, aliases, refinements, constants and specification
  functions, never its functions or lemmas, whose declarations are surface only
  when public. A specification function's `requires` belongs to its signature.

- **D-94. Measure as records, then check.** `check --strict-dependencies` reports
  findings as `undeclared-reference` and `private-exposure` records (lines in human
  output), not as diagnostics, so that they stay separate from ordinary failures. A
  package whose front end fails, or one of whose dependencies could not be checked,
  is listed as not measured with that reason; its ordinary diagnostics are shown.
  Afterwards the root, if it compiled, is checked and proved as by `check`, so a
  later proof failure follows the findings instead of hiding them. When a package
  that opted in has findings, the measurement stops there instead, because `check`
  refuses that graph and must not appear to pass. Stored proof scripts are
  counted, never called clean.

- **D-95. The consuming directory owns the selection.** The root and its
  path-reachable editable libraries contribute requests to one solve. A nested
  source lock cannot choose a second version for part of the graph.

- **D-96. Seed the solver with editable ownership.** Editable packages already
  own their names and modules, including local modules of a binary root. A
  declared generator output reserves its module even before the first generation.
  Testing candidates against these facts lets an older admissible release win.
  Only the root's ranges and explicit operator pins bind registry sibling paths
  on a first fetch.

- **D-97. Record source requests as decoded values.** Format 3 records each
  editable name, each registry pin and every outgoing path or registry request.
  Comparing these values on load allows TOML formatting changes and detects a
  change to the reviewed selection. The plan binds the canonical lock digest.

- **D-98. Reserve the consuming root's control paths.** An editable dependency,
  replacement or generator must acquire its inputs outside the root's object
  store and source lock. Other packages can use the same filenames for their
  own files.

- **D-99. Resolve replacement edges in the target's source space.** Editable
  path targets have captured directories. Pinned path targets have logical
  catalog names. An unreplaced registry target needs a matching locked request.
  These identities let the driver check the replacement without acquisition.

- **D-100. Keep portable verification self-contained.** A bundle or release
  sidecar must describe a fully pinned root. A format 3 lock can name a valid
  directory outside a bundle, so the verifier rejects it before following paths.

- **D-101. The format version is the source mode, held as a value.** The certificate
  model records its mode (an editable tree, a pinned root, or an editable root with
  a registry selection) together with the lock digest that versions 2 and 3 bind,
  and writes the mode as `ofuda`. Only the loaded source lock decides it. Comparison
  reports `ofuda` among the source fields. A version 2 and a version 3 certificate
  with the same lock digest are verified from different places, so they must never
  be equal; a mode derived from the digest or from the files beside the certificate
  would let one stand for the other.

- **D-102. Check the selection before compiling, in every direction.** `verify`
  decides from the certificate's version alone where the sources come from, and at
  step 2 refuses a selection the certificate does not bind before the front end
  runs: a version 1 certificate in a directory with any source lock, including one
  that does not parse; a version 2 certificate beside another lock; a version 3
  certificate without a format 3 lock of the bound digest. The lock is parsed
  without the directory layout check, so a pinned lock beside a manifest is reported
  as the wrong format rather than as an ambiguous directory. A lock replaced between
  the check and the load is still refused at step 4, because the regenerated
  certificate takes its mode and digest from the lock the compiler loaded.

- **D-103. Name the bound lock in every release that has one.** The human output
  and the `release` record give the source lock digest for versions 2 and 3. The
  version 1 record omits the field rather than writing `null`, so its bytes do not
  change.
- **D-104. A declaration forces only the pin it excludes.** A starting pin is
  released without being named when one registry request of an editable package,
  naming the lock's registry, does not admit its held version. Every such request
  is recorded as a cause with the request the lock held for that declarer, or
  none. Rejected: re-resolving everything a changed declaration reaches, and
  letting a forced release move the held pins its new release needs. Either would
  let candidate manifests, the search order or `--pin` decide what moves, so such
  a conflict refuses the update and names the pin to add.

- **D-105. Review editable packages by reference.** The starting side reads the
  lock and its pinned objects only, because the editable directories it names may
  be gone. Source, policy and capability changes are compared over registry pins.
  Each editable package of the proposed side is listed with its capabilities and
  policy digest, and each changed request with its manifest path relative to the
  root, line and column. Rejected: snapshotting editable sources, which are
  reviewed in their checkouts and have no starting snapshot, and absolute paths,
  which would tie the digest to the project's location. A layout edit that moves
  a changed declaration changes the digest.

- **D-106. Applying acquires nothing.** The preview read every object that the
  same inputs need, so `--apply` refuses before acquiring an object the store
  lacks. Rejected: acquiring during the recomputation as a format 2 update does,
  which lets a manifest edited after the preview add objects before the digest
  comparison refuses. A store pruned between preview and apply is refused the
  same way; preview again.

- **D-107. Editable names are not pins.** Naming an editable package, or a pin
  whose name is editable on the proposed side, is refused, and the proposal
  reports the transition. A starting pin whose name became editable is not held.
  Rejected: accepting such a name as a no-op, which hides that nothing can move.
  A manifest whose root name differs from the lock's needs a fresh selection, as
  a change of registry does, because the lock's root is its identity.

- **D-108. An empty selection is still a selection.** Removing the last registry
  request yields a format 3 lock with no pins that keeps the registry name and the
  proposal's index digest. Rejected: refusing it because a path-only root needs no
  lock, which would force a deleted lock and a fresh fetch when a request returns.

<!-- BEGIN milestone 8 A -->

- **D-110. Compare the resolved declaration closure.** Give each module its
  selected package owner on each side. Length-frame the normalized typed
  declarations and their dependency edges before hashing. A retained entry
  with equal closure digests can reuse the baseline's contract. The interface
  digest continues to identify the original specification bytes.

- **D-111. Reindex the two logical environments independently.** Preserve
  recursive calls, private definitions and nominal identities. Render and
  validate a single proof-only program with a synthetic unit entry. A
  correspondence between distinct nominal carriers must account for their
  fields or variants recursively before any value crosses sides.

- **D-112. Identify a witness by its full comparison obligation id.** A single
  public declaration can have several ordered conclusions with the same class.
  The id identifies the exact failing conclusion, its binder types and the
  established prefix that must be proved again in the closed goal. The
  ensures-equivalence comparison reports narrowing independently of the
  implications required for compatibility.

- **D-113. An executable function's result type is invariant.** A client can
  bind `let mut v = get();` and assign `v = 3;` in a loop. At the loop cut,
  the inferred type of `v` still gives `v < 5` in OLD. Widening the private
  refinement to `v < 10` loses that proof. The one-way assignment rule accepts
  this widening because every OLD member remains assignable in NEW. We require
  equivalent membership in both directions, including the hidden fields of a
  returned struct. Specification functions produce immutable ghost bindings.

- **D-114. A difference confined to refinement declarations is unknown.**
  For a parameter, result, public field, alias target or refinement base, strip
  refinements recursively and retain struct and enum identities. If the source
  types differ but those bases agree, a client may still type-check by proving
  a coercion. The difference alone establishes no break.

- **D-115. Compare a constant's type as clients receive it.** A constant use
  erases a refinement to its base and applies the same erasure to elements of
  arrays and options. A private refinement reached only through an erased leaf
  needs no membership comparison. Struct and enum types retain their identity
  and remain invariant.

A sealed example must state a well-formed outcome for either polarity. If NEW
narrows its result type so that an OLD negative example's outcome falls outside
it, the comparison reports that example as invalidated.

<!-- END milestone 8 A -->

<!-- milestone 8, package B: frozen closures and `test --bounds` (D-120 to D-128) -->
- **D-120. A closure is identified by what is compiled.** The closure record holds,
  per package, its version, its source digest (the compiler-read snapshot without
  `Kamotsu.lock`, generator tool and inputs included), its policy digest, its owned
  modules and its decoded requests: `["path", target]` and `["registry", range]`.
  Rejected: binding a Git pin, a lock or index digest, a registry name or a path,
  any of which gives the same compiled bytes different identities across a mirror,
  a lock format, an index extension or a relocation. The registry name is left out
  of registry edges because a resolution uses one registry and renaming it changes
  nothing compiled.

- **D-121. A projection follows the lock, not a new resolution.** The subgraph of a
  pinned subject is the set its recorded edges reach, with the lock's exact pins and
  versions; the subject itself must be reached by those edges from the lock's root or,
  in format 3, from an editable package, which roots the pinned subgraphs (a format 3
  lock already requires every record to be reachable from its root, so the two starts
  agree there). Every object is rehashed and its manifest requests compared with the
  recorded edges. No editable directory or manifest is opened, so a format 3 lock
  projects without its editable checkouts. Rejected: writing a projected lock with
  `root_requirement = "=VERSION"`; the request is used only inside the traversal
  that checks versions and ranges, and no projected lock exists.

- **D-122. A floor is an inclusive declared stable endpoint.** Caret, tilde, exact,
  `>=`, bare and numeric-prefix wildcard ranges contribute their stated version with
  omitted components zero; a conjunction contributes its greatest endpoint only when
  that version satisfies the whole range. Rejected: the oldest index release inside
  the range, which tests the index rather than the declaration, and inventing the
  successor of a strict `>` bound.

- **D-123. A bounds case holds only what it cannot choose.** It keeps a pinned root's
  version and Git pin and the starting binding of a package that a path declaration
  reaches and neither a root range nor a pin does (a range from another package may
  reach it as well); every other package is chosen afresh. A path edge found after
  a fresh choice turns that choice into a conflict, so the search backtracks to the
  starting binding. That binding may be yanked, so a locked package's exact starting
  release stays a candidate while backtracking, and a completed selection may keep a
  yanked release only where it holds it; the order in which the search meets the path
  declaration decides nothing. A `--pin` that a case does not reach imposes nothing,
  because one set of pins applies to cases that reach different graphs; a `--pin`
  naming an editable package is refused before any case (D-107). Rejected: holding every
  starting pin, which tests the lock instead of the floor, and the update rule that
  refuses an unreached pin.

- **D-124. A floor must be a published release, checked before solving.** A floor
  that the index lacks or yanks fails its cases at stage `floor` with reason
  `floor NAME@VERSION is not in the index` or `… is yanked`; the name keeps the
  joint case's reason unambiguous. A `--pin` that differs from a forced floor fails
  the case at stage `resolve` without a solve.

- **D-125. Case locks are kept and never replaced.** Each lock is written under
  `target/kamotsu/bounds/v1/<run>/` through a private staging directory and a hard link
  to its name, which fails instead of replacing a file there, also when two runs race.
  `<run>` binds the closure identity, the active source lock's digest, the index digest,
  the root's proof lock digest, the toolchain build and the `--pin` map, in that order.
  An existing file must hold the same bytes. Rejected: overwriting, which would hide
  inputs that changed outside the run identity; a rename, which replaces a file that a
  concurrent run published after this one found the name free; and cleaning up,
  because the locks reproduce the cases. A root without ranges records its active
  lock's bytes as the joint lock.

- **D-126. A case compiles exactly its recorded lock.** A format 3 case completes the
  frozen editable closure with the case lock; a format 2 case rebuilds the pinned graph
  from it with the root's proof lock bytes captured at the freeze and never reads
  `Kamotsu.lock` again, so every case admits under the proof inputs the run identity
  names. The graph's and the compiled
  package's selection digests must equal the written file's. Admission is ordinary
  `compiler::check`, and the tests run through the loaded-package portion of `test`,
  so no lock is written. New objects may enter the control directory's object store
  from the local checkouts beside the index, as during a fetch; the store is
  content-addressed and is not an active lock.

- **D-127. Stages, codes and usage.** A failed graph reconstruction or compilation
  counts as stage `check`. Each case reports `K0508` for every unusable floor it
  forces, `K0509` when it has no selection or cannot record it, and `K0510` after a
  failure at `check` or `test`. The run exits 3 only when every failed case failed
  with status 3. `--index` without ranges, ranges without `--index`, `--pin` or
  `--expect-index` without `--index`, `--native`, `--replace`, `--workspace`,
  `--member`, `--expect-plan` and `--plan-file` are usage errors (`K0001`). Rejected:
  `K0006` for `--replace`, whose message lists `test` among the commands that accept it.

- **D-128. The run names its closure and its selection.** The `bounds` record carries
  `closure`, the frozen closure identity, beside `root`, `run`, `index`, `cases` and
  `passed`, so a floor run can be matched with the closure a compatibility certificate
  names. The run identity also binds the active source lock's digest (null without
  one), after the closure: two locks that select the same compiled closure with
  different pin metadata or root request start from different selections, so their
  cases run in different directories. Rejected: the closure alone, under which such
  runs share case files.
<!-- end milestone 8, package B -->

<!-- milestone 8, package C: compatibility certificates (D-130 to D-139, D-149 to D-151) -->
- **D-130. Compatibility is directional.** Compare two frozen closures of one
  package, including same-version edits. A selected pinned subject is rooted at its
  own package. Both compilations consume their own captured buffers.

- **D-131. A client's own examples are the exception.** Clients can rely on every
  OLD entry remaining admissible and its guarantees holding for all NEW outcomes.
  A client-authored example can select an outcome NEW excludes. Record in
  `narrowed` each retained public executable function for which ensures equivalence
  on OLD entries was unproved. Preserve OLD's sealed examples of public targets
  and the binary entry individually, including examples no longer in NEW.

- **D-132. Structural findings precede semantic findings.** Regenerate typed and
  manifest differences from both front-end outputs. Order findings by owner, module,
  name and kind, then rule or obligation. A structural break has zero proof rows.

- **D-133. Compare the promises of every owner.** Preserve grants, effects of all
  declared functions, public edges, strictness, module ownership and the package
  owners exposed by a public alias to a strict client. Apply the policy composition
  rule field by field to source promises. Kernel lists, reviewers and rebuild
  requirements stay recorded for release verification.

- **D-134. Qualify each claimed verdict separately.** A positive claim needs full
  qualification on each side. A semantic break needs full OLD qualification, NEW
  definition and specification qualification with an empty ledger, and the replayed
  closed refutation. NEW's executable proofs and compiler policy can fail after a
  genuine break. They are unnecessary to establish that break.

- **D-135. Source policy counts proved examples.** Each example contributes to its
  declared polarity only when all its ordinary example goals have replayed.
  Comparing an old observation against NEW creates no example for NEW's policy.
  An old regular public function keeps its source-policy coverage if marked as a test.

- **D-136. One installed replay profile verifies every phase.** Regenerate each
  goal and its base from the typed program under `makoto-linear/3`. Independent
  evidence replay supplies every proof row. A package requiring Lean remains open.

- **D-137. Closed public counterexamples certify semantic breaks.** Enumerate
  candidate entries and outcomes independently, including final referents. Decode
  bindings by regenerated type. Replay the goal asserting the antecedents, the
  required guards and the negated conclusion. An exhausted search or a failed
  transport goal provides no counterexample.

- **D-138. Publication binds the full record and evidence.** Bind OLD's closure,
  root, version, policy, sealed interfaces and ordinary proof base into the
  baseline. Bind both closures, the toolchain, verdict, break, added modules,
  narrowed functions and ordered proofs into the certificate. Publish its canonical
  record together with the evidence only after replay.

- **D-139. Labels come from replay of the actual pair.** Replay at most sixteen
  candidates in digest order. Use the smallest valid digest among agreeing
  certificates. An empty valid set or an overfull directory yields unchecked.
  Conflicting valid verdicts refuse the preview. The consuming root checks its own
  module namespace after updating.

- **D-149. Preserve attainable client specification policy.** Apply OLD's attained
  example minima and sealed-contract requirement to every NEW public non-test
  executable, including additions. A regression leaves the comparison open.

- **D-150. Bound certificate input before replay.** Limit a record to 8 MiB, a
  machine-integer binding to 39 decimal digits plus its optional sign, and an `int` or
  `nat` binding to 1,024, which leaves room for the constants of field arithmetic.
  Verify tuple arity before decoding its values.

- **D-151. Bound preview directory scans separately from replay.** A pair can
  have at most 16 digest-named candidates and at most 4,096 total entries.
  Either excess gives an unchecked label with its own reason.
<!-- end milestone 8, package C -->

<!-- milestone 8, package D: compatibility labels and update policy (D-140 to D-148, D-154 to D-158) -->
- **D-140. A row for every changed common pin.** An update preview makes a compatibility
  row for each name that both selections hold whose Git pin or selected version differs,
  whatever the reason: a named or forced move, a downgrade, or another commit of the same
  version. The test is on the pins, not on the proposal's outcome records, so no change
  of source escapes it. A repin whose closure does not change (a README edit) still has a
  row and still needs a certificate for its pair. Rejected: labeling equal closures
  compatible without a certificate; a label states what replayed certificates establish.
  An introduction or a removal has no pair and keeps its existing record.

- **D-141. Both sides are the actual selections.** Each side is `frozen::project` of the
  starting or the proposed lock at that package: the subgraph that the consumer compiles,
  with its own transitive pins. A certificate issued for the same two releases over other
  transitive pins names other closure identities and does not label the row. Every row
  carries both identities, also when unchecked, so that the operator can certify exactly
  that pair. Rejected: keying certificates by name and version, which would let a
  certificate vouch for a dependency selection it never compiled.

- **D-142. Transitions between a pin and an editable directory.** Both legs have a row.
  Registry to editable freezes the proposed side from the buffers the update captured:
  the package and what it reaches in the proposed mixed graph, so equal compiler-read
  files give the registry release's own identity. Editable to registry has no starting
  side, because the starting side has no snapshot of editable sources (D-105), and the row
  is unchecked with that reason. Rejected: reading the editable directory a second time,
  which could label sources other than the ones the proposal reviewed.

- **D-143. A side that cannot be frozen is unchecked, not an error.** A failed projection
  gives a null closure and an unchecked row whose reason is the projection's message. Only
  `label`'s own error, two valid certificates with different verdicts (`K0211`), fails the
  preview, with that diagnostic unchanged. Rejected: failing the preview, which would block
  an update that no policy requires certification for. A requiring root still refuses the
  row.

- **D-144. `require_certified` is not package policy.** `[updates] require_certified` is
  read into `ofuda::policy::UpdatePolicy`, separately from `Policy`. It never enters
  `Policy`, its canonical encoding or digest, or an Ofuda, and it is never composed with a
  dependency's file. A verifier policy that contains the table is refused with `O0202`.
  Rejected: the earlier draft that made it a package-policy key composed by OR. A
  dependency would then impose its preference on its consumers' updates, and the key would
  have entered the policy that releases and verification evaluate.

- **D-145. Whose requirement applies.** The consuming root's: its captured `Kotowari.toml`
  for an editable root, and both endpoints' files when a pinned root itself moves, either
  requirement sufficing. Rejected: only the proposed endpoint, which would let an update
  lift the requirement in the step it governs, and only the starting endpoint, which would
  ignore a root that adopts the requirement together with its own new release.

- **D-146. Schema v3 binds the labels and the decision.** The review gains `compatibility`,
  `require_certified` and `apply_allowed`, and the digest is
  `H("makoto.source-update.v3", review)`. `--apply` recomputes rows, labels, certificate
  digests and the policy decision, compares the digest, and only then applies the policy
  and the existing guarded install. A digest mismatch keeps its message (`K0003`); a policy
  refusal is one `K0012` per refused row, exit 1, before anything is installed. A preview
  that the policy blocks still succeeds with `apply_allowed: false`, so the operator sees
  what to certify. Rejected: trusting labels recorded at preview time, which a removed or
  replaced certificate would make stale.

- **D-147. Where certificates are found.** `--cert-dir DIR` on both `--preview` and
  `--apply`, relative to the invocation directory, defaulting to
  `target/kamotsu/compat/v1` under the control directory, where `compat` publishes. The
  apply needs the same directory as the preview, as it needs the same `--pin` options: a
  different directory can give different labels and so a different digest. A missing
  directory holds no certificate.

- **D-148. Words and codes.** Human output says certified compatible, certified
  incompatible and unchecked, with the deciding certificate or the reason, and the two
  closure identities (`unavailable` for a missing side). `K0012` is the code the contract
  allocated for the policy refusal; `O0202` is the next free policy-file code.

- **D-154. A refusal keeps the locks, not the store.** A pinned update acquires the
  proposed sources into the control's content-addressed store while it resolves, before
  the digest is compared and the policy decides, as every update has since the store
  existed. A previewed, stale or refused update therefore leaves both locks byte for byte
  as they were, and the objects it fetched in the store, where no lock names them, as
  after a preview (D-126). Rejected: promising an unchanged store, which the resolution
  order does not keep; staging acquisitions for a refusal, which belongs to no milestone
  yet.

- **D-155. `help` is a command only in the command position.** The global argument scan
  takes a bare `help` as the help command only before any other non-option argument; after
  a command it is an operand, so `--cert-dir help`, `--index help` or a package named `help`
  mean what `./help` means. `-h` and `--help` work anywhere. Rejected: a special case for
  `--cert-dir`, which would leave every other operand spelled `help` swallowed.

- **D-156. Introduced and dropped compare complete selections.** `introduced` and
  `dropped` list the names absent from the other complete selection, pinned and editable
  names together, in JSON and human output. A package that moves between a pin and an
  editable directory stays selected: it has its `transitions` entry and its compatibility
  row and is neither introduced nor dropped. Rejected: comparing the pinned maps only, which
  reported such a package as dropped beside its transition.

- **D-157. Update diagnostics keep their code and location.** An editable root's loader
  error, among them an invalid `[updates]` table or a `Kotowari.toml` that is not UTF-8,
  reaches the operator as the diagnostic `check` reports, with its logical path and span,
  instead of a `K0003` that folds it into its message. `require_certified` returns its own
  parse errors the same way, with a note naming the endpoint of a moving pinned root.
  A pinned release's file is checked earlier by the pinned package loader, whose
  diagnostics are still folded; carrying them needs a structured error through
  `SourceLock::resolve`, which fetch and bounds share. Exit status stays 1.

- **D-158. `K0012` points at the deciding declaration.** `UpdatePolicy` records the span of
  the `require_certified` key. Each refusal is reported at that key in the root's file, by
  its logical path `Kotowari.toml`. When a pinned root moves, the first endpoint that
  requires certification decides, the starting one before the proposed one, and a note
  names it. The location stays out of the `update` record and the digest: the decision is
  `require_certified`, and whitespace or comments that move the key decide nothing.
  Rejected: recording it without hashing it, which would put unreviewed content in a
  reviewed record.
<!-- end milestone 8, package D -->

- **D-159. The host runtime loads no OpenSSL configuration file.** A checked executable
  that links `libcrypto` calls `OPENSSL_init_crypto(OPENSSL_INIT_NO_LOAD_CONFIG, NULL)`
  first in `mk_os_init`, before any other OpenSSL call, and stops if the call fails.
  OpenSSL settles its configuration once per process, so the later implicit requests
  (every algorithm fetch, and `OPENSSL_init_ssl` as `SSL_CTX_new` calls it, which asks
  for the configuration unless its caller passes `OPENSSL_INIT_NO_LOAD_CONFIG`) load
  nothing. Neither `OPENSSL_CONF` nor the `openssl.cnf` in the
  directory compiled into the archive is read, and with them go provider modules,
  engines, default properties and the `ssl_conf` policy. The default library context
  then holds the default provider built into the measured archive and nothing else.
  Measured on OpenSSL 3.5.10 before the change: a configuration that activates the null
  provider alone made `os_x25519_public` return an error and left the program's output
  zero, and one whose `system_default` section sets `Ciphersuites =
  TLS_AES_128_CCM_SHA256` made `os_tls_verified` fail against a server with default
  suites. Both files are now regressions of the host component tests.
  Two alternatives were rejected. A private `OSSL_LIB_CTX` with the default provider
  loaded explicitly, on its own: `SSL_CTX_new_ex` on a private context still runs
  `OPENSSL_init_ssl`, which loads the process configuration and applies its
  `system_default` section to the new context, so the same `Ciphersuites` file changes
  the handshake of a client that never touches the default context (reproduced with a
  119-byte file that selects `TLS_AES_128_GCM_SHA256`); and `EVP_chacha20_poly1305()`
  in `host_crypto.c` fetches from the default context, so the null-provider file still
  breaks the AEAD. Both together: once no configuration is loaded the two contexts hold
  the same provider, so the private one binds nothing more, while it adds a start-up
  allocation that can fail and requires every fetch and the TLS context to be rewritten
  to the explicit-context forms. What OpenSSL still reads at run time is listed in ch.
  05 §2.3: the trust store (D-160), the operating system's random source and
  `OPENSSL_armcap`.

- **D-160. `os_tls_verified` trusts OpenSSL's default certificate store, and the
  language chapter says which files that is.** The operation keeps the trust source it
  was documented with ("the OpenSSL trust store"), now stated exactly in ch. 01 §6.4:
  the file `SSL_CERT_FILE` names, else `cert.pem` in the directory compiled into the
  linked `libcrypto`; and the hashed directories `SSL_CERT_DIR` names, else `certs`
  there. A set-user-ID or set-group-ID process ignores the two variables, so a private
  authority named there is not trusted in such a process. The compiled-in directory is
  part of the measured archive bytes. The store's
  content is read when the operation runs and is in no digest: it is an input of the
  running program, like its peer and the clock, and the party that runs the program
  chooses it. Four alternatives were rejected, each a change of the language's meaning
  of the operation. A fixed file such as `/etc/ssl/cert.pem`: the TLS qualification
  trusts a private test authority through `SSL_CERT_FILE` alone, which would then
  require editing a system file, and existing programs would silently move from
  Homebrew's root set to Apple's. The macOS keychain: a root an administrator added to
  the keychain would be trusted with no file to inspect, and the Security framework
  would be a second dynamic library, which the checked link refuses (D-162). Anchors
  supplied by the program: `os_tls_verified(handle, host, n, alpn, alpn_len)` has no
  parameter for them; that is a new operation, to be proposed as one. Roots bound into
  the build and its approval digest: an authority withdrawn after the build stays
  trusted until every program is rebuilt, and each root-store update invalidates the
  approvals of unchanged programs.

- **D-161. A checked build binds the headers its host runtime reads.** `native` gains
  `host_runtime` for the checked classes of a root whose sources name an operation of
  the external host runtime: the digest of one list per translation unit of the
  runtime, holding the unit's name, the names of the staged library headers it reads
  and the sorted `(name, content digest)` list of the SDK and compiler files it reads.
  A list is the recipe compiler's dependency report for its unit, taken at measurement
  time against verified copies of the measured library headers, for every unit a build
  of the root may compile (a plan reads its needs from source text and can overstate
  them, so the units of every smaller need are included). A unit is inventoried, and
  later compiled, in a directory of its own with the headers of the libraries it
  includes and no other. The build requires the dependency report of each unit to be
  its own source, staged library headers and exactly the inventoried files with
  unchanged bytes. The generated unit stays under the prelude inventory. Four cases
  shaped these rules. A library header that tests for an optional SDK header with
  `__has_include` reads other code once that header is removed, and its report then
  names fewer files, none of them changed: the report must equal the inventory, not
  lie within it. An assembler `.incbin` directive reads a file that no report names:
  inline assembly is disabled in the runtime's units. A header that changes between
  the inventories of two units would leave one name with two contents, of which the
  digest could hold one: the measurement stops. A header of one library that tests for
  a header of another would make a unit's report depend on which libraries the root
  links: each unit sees its own libraries alone. A library header that includes
  `openssl/BuildConfig.h` where the measured file is `openssl/buildconfig.h` finds it
  in a stage on a volume that ignores case and not on another: the names of the
  library headers a unit reads are in its list. For the same reason every staged copy
  is a new file: a prefix that holds `Config.h` and `config.h` is refused in such a
  stage, where the second copy would replace the verified first. The lists are hashed
  per unit and not
  as one union: with a union, an inventory that moved an optional header from the TLS
  unit's list to the plain unit's would have the approved digest, and a TLS unit
  compiled after that header was removed would match its list. The inventory does not
  measure the compiler again. It uses the compiler the process measured for the
  recipe. A build checks the tools again and requires the report of each unit to equal
  that unit's list, which the digest holds, so an inventory taken with a compiler
  replaced in between leads to another digest or to a refusal. Known limit, unchanged:
  the generated unit is checked as a closed build checks it. Its report must lie within
  the recipe's prelude inventory, so neither the exact-set rule nor the inline-assembly
  restriction applies to it; applying them changes the recipe's arguments and with
  them every release identity, which is a decision of its own.
  Rejected, each with its counterexample. Extending the recipe's SDK identity: the
  recipe digest is in every release approval and Ofuda, so an edit of `netdb.h` would
  change the identity of pure programs that never read it, and the set depends on the
  installed OpenSSL headers, which the recipe does not know. A list of headers written
  into the toolchain: `host.c` reads 168 headers without `MK_TLS` and 196 with it,
  because `openssl/ssl.h` includes SDK headers of its own, so a fixed list is wrong
  after the next OpenSSL or SDK update, and a list that is too long admits files no
  compile read. The whole `usr/include` tree (3,528 files): an unrelated header changes
  every approval, and the compiler's own `stdarg.h` and `stddef.h` lie outside it.
  Attaching the digest to each host-library entry: a program that only opens files
  links no library and has no entry, and its `host.c` still reads 23 headers outside
  the prelude. Consequence: the checked records of roots that name a host operation
  gain the field, including roots that link no library, which now have a host entry.
  Records of roots without such an operation, and of all releases, have the fields they
  had; their digests are equal only for an equal toolchain build, which every record
  names and which changes with any change of the toolchain's sources. After approval
  the process supplies only what the approved record binds: a measurement it took for
  another root is dropped. The inventory compiles in a scratch directory under `TMPDIR`
  (availability only).

- **D-162. The checked host link is the recipe's linker.** The checked host build no
  longer links through the clang driver. It runs `ld` with the closed link's arguments
  (`-Z`, `-ignore_auto_link`, the fixed platform version and SDK root) plus
  `-dead_strip` and `-S`, with the generated object, the runtime's objects, the staged archives
  and the SDK's `libSystem` stub as inputs, and then checks the linker's dependency
  report as a closed build does: every staged input was opened, and every other opened
  file is an input of the recipe with unchanged bytes. The linked dynamic libraries
  must be `libSystem` alone, which the build checks on the linked program before it
  publishes it. That check is also what refuses a dynamic library stored as
  `lib/libblst.a`: measurement binds the bytes of that file and not its kind, and a
  link against it records an install name that is resolved when the program runs. `-fatal_warnings` is replaced by an explicit check that
  admits one report, a staged archive member built for a newer macOS than the
  deployment target, since Homebrew builds its archives for the macOS it runs on.
  `-S` omits the debug map, because a staged archive member built with debug
  information would put the path of the stage, which differs in every build, into the
  executable.
  Rejected: keeping the driver and adding the digest of `libclang_rt.osx.a` to the
  identity. The driver, not the recipe, composes that link line (library search
  directories, the runtime archive, automatic linking requested by objects), so one
  more digest does not close its inputs, and a program whose object calls
  `__builtin_available` takes `___isPlatformVersionAtLeast` from that archive, as
  measured with the recipe's compiler. Under the recipe's linker the same program
  fails to link, which is the regression. Helpers that `libSystem` exports, such as
  `___udivti3`, resolve there as in a closed link. Known limit, unchanged by this
  decision: the executable is stamped for macOS 14.0 while Homebrew's archive members
  target the installed macOS, so it is only known to run on the build host's version.

- **D-163. Windows publication switches a generation pointer file.** Windows permits
  atomic replacement of a regular file and restricts directory replacement. The
  publisher writes the Ofuda digest to `target/release` at the final commit step.
  It reports the immutable paths under `target/releases/<digest>` and retains
  the preceding generation. This works with ordinary user privileges. The Windows-only
  `winapi-util` dependency supplies the volume, file identity and hard-link count
  for an opened handle. The publisher uses those values to detect a replaced
  stage root and reject multiply linked staged files.

## Services profile 0.2 (chapter 09)

Entries D-164 to D-203 define the 0.2 services profile. Chapter 09 states its scope and
acceptance, and the [0.2] sections of chapters 01 to 05 state its rules. The motivating
workload is the Rust services of the Niue payment gateway: about 129K non-test lines of
actix-web, tokio, reqwest and serde code, with Kasumi as the only state store.

- **D-164 (owner, 2026-12-10). The services language features come before S1.** The
  owner's instruction: "add all the features to makoto that you need like heap
  allocation, generics, traits, results, threads, etc. create web frameworks like actix
  and tokio for makoto too". This changes the order of D-11 and of the roadmap, where S1
  preceded every large extension. Consequence, stated plainly: every 0.2 feature lands at
  assurance stage **S0**. Monomorphisation, closure conversion, drop elaboration, the new
  Ukehi rules, the intrinsic contracts and the concurrent runtime all join the trusted
  base. They stay there until S1 formalises the 0.2 Core and proves `AllGoals → Correct`
  for it, and until S3 for the runtime and back end. An Ofuda of a 0.2 program says S0
  and lists the larger base (ch. 05 §11.5). D-11 now reads: S1 precedes every language
  extension after 0.2. The design constraint that keeps S1 achievable is D-165.
  Rejected: shipping 0.2 features with weaker checking until S1. A feature whose
  verification story is not sound is still refused by the compiler.
- **D-165. One Core, grown by the fewest node kinds, and kept monomorphic.** Generics,
  traits, tuples, `Result`, methods, closures, function values, `for`, strings and
  `?` desugar in the front end to constructs Core already has. Core gains these and
  nothing else: two integer types; the types `Box`, `Vec`, `Shared`, `Mutex`, `Atomic`
  and `Task`; enum payloads; aggregate refinements; linear structs; the statements
  `Break`, `Continue`, `VariantCheck`, `RangeCheck`, `Drop`, `Spawn` and `WithLock`; the
  rvalues `Tag` and `Unbox`; the projections `Deref`, `Variant` and `Range`; binding
  variant patterns; constant borrows; `partial`; seven effects; the specification types
  `Map` and `Set`; and the families of polymorphic intrinsic records (ch. 03 §6). Every addition serializes with
  skip-if-default, so a 0.1 program keeps its exact Core bytes and Core digest. Rejected:
  type variables and trait dictionaries in Core. They would double the S1
  formalisation, and the logic would need polymorphic definitions.
- **D-166. Generics are monomorphised before Core, and every instance is verified.** The
  front end instantiates generic functions, structs and enums at every type the linked
  program uses. Each instance is an ordinary Core item with a canonical instance name (ch.
  03 §6.1), and Ukehi verifies each one by the 0.1 rules. A call inside an instance uses
  the declared contract of the function it resolves to, as every 0.1 call does. An error in
  generic code is therefore reported at an instance, with the instantiation chain.
  Polymorphic recursion and instantiation deeper than 64 are refused. Rejected: verifying
  the generic template once with abstract type parameters. It is the better long-term
  design, and it can be added later without changing Core (D-165). It needs parametric
  goals and trait-bound contracts in the logic, which is S1-sized work.
- **D-167. Traits use static dispatch, and their laws are lemmas that every impl
  proves.** A trait declares exec methods with contracts, `spec fn`s and `lemma`s. An impl
  supplies each method, each spec function and a proof of each lemma. Each impl method
  must refine the trait method's contract. Ukehi emits the two implications as
  `impl_contract` goals (ch. 04 §9.6). Generic code invokes a law as a ghost lemma call,
  `K::lt_trans(a, b, c)`, which in an instance resolves to the impl's proved lemma.
  Coherence: at most one impl per trait and type in the linked program, declared in the
  package of the trait or of the type. Supertraits, generic traits (`From<T>`) and default
  method bodies are included. Default bodies are copied and verified per impl. Associated
  types, associated constants, blanket impls (`impl<T: A> B for T`), specialisation and
  `dyn Trait` are excluded. Rejected: unchecked laws, which would make `Ord` mean only a
  method name.
- **D-168. Function values are contracted function types, defunctionalised in the front
  end.** `fn(&Request, &State) -> Response uses net requires … ensures …` is a value type.
  A function item or closure becomes a value of such a type only by a checked coercion:
  the target's precondition with `wf` must imply the source's precondition, and the
  source's postcondition must imply the target's. For each function type, the front end
  generates an enum with one variant per coerced source (closure captures are variant
  payloads) and a dispatch function that carries the type's contract and matches on the
  variant. The coercion obligations are then the dispatch function's ordinary
  `precondition` and `postcondition` goals. Each goal is spanned at its coercion site.
  Closures capture by move. A closure that captures by borrow is call-scoped: it may only
  be passed directly as an argument to an `impl Fn…` parameter. Monomorphisation then
  lifts its borrows into reference parameters of the instance, so Core still has
  references only as parameters. A call cycle through function values is a call-graph
  cycle and is refused like mutual recursion. Rejected: C function pointers and vtables
  in Core, which leave the whole-program call graph; `dyn Trait`, which desugars the same
  way and is deferred only to bound the 0.2 scope.
- **D-169. Tuples are anonymous structs. `Result` is a library enum, and `?` is sugar.**
  Core adds payload fields to enum variants, a `Tag` rvalue, a `VariantCheck` statement
  with fault class `variant`, a `Variant(k)` place projection valid only under a
  dominating check (the same provenance rule as `BoundsCheck` and `Index`), and variant
  patterns that bind by move or copy. Matching on a place that is not moved inspects the
  tag and projects in place, so a match behind a reference moves nothing out.
  `Option<T>` stays built in, now with any payload. `e?` desugars to a `match` that returns
  `Err(From::from(x))`. Rejected: lowering payload enums to structs with option fields.
  That loses exhaustiveness, and with it the `wf` facts the logic gets from inductives.
- **D-170. Elements and subslices can be borrowed, with proved disjointness.** Call
  arguments may borrow `a[i]`, `a[lo..hi]`, fields, variant payloads and the referent of a
  `Box`. Two loans of one root are allowed when their paths are disjoint. Different
  fields are disjoint statically. Index and range paths raise a `disjoint` obligation:
  `i ≠ j`; `i < lo ∨ hi ≤ i`; `hi₁ ≤ lo₂ ∨ hi₂ ≤ lo₁`; an empty range is disjoint from
  every path. A `RangeCheck` statement, fault class `bounds`, establishes
  `lo ≤ hi ≤ len`. Write-back updates one element, or splices a subslice of unchanged
  length (D-39). Rejected: keeping whole-root exclusion. `split_at_mut` and in-place
  codecs cannot be written under it.
- **D-171. Loops: `for` desugars, while `break` and `continue` are Core statements.**
  `for i in a..b` and `for x in &v`, `&mut v` and `v` lower to `While` with an
  automatically conjoined invariant (`a ≤ i ≤ b`, length unchanged) and an automatic
  `decreases`. `loop` is `While` with condition `true`. It needs `decreases` unless it is
  in a `partial fn`. `continue` owes the invariants and the decrease at its site. A
  `break` state joins the loop exit without the negated condition. Labels lower to loop
  depth. Rejected: flag variables. They multiply paths in every goal and hide the exits
  from the reader of Core.
- **D-172. Heap values have value semantics.** `Box<T>` is logically `T`. `Vec<T>` is
  logically a `Seq<T>` together with a capacity. `Shared<T>` (the `Arc` role) is logically
  an immutable `T`. Without raw pointers or stored references, an owned heap value has no
  aliases, so its meaning is its value and its address is a back-end detail. `String`,
  `VecDeque`, `HashMap`, `BTreeMap` and `HashSet` are Makoto source in `std`, verified
  like any library against `Seq` and `Map` views. `BTreeMap` begins as a sorted vector
  behind the final contract. Rejected: raw pointers with ghost permissions as the
  foundation. That needs a separation-logic heap and prophecies, which is the S1+ design
  of roadmap 0.4.
- **D-173. Allocation is fallible at every site.** The only allocating operations are
  `vec_try_reserve` (returns `bool`), `box_try_new`, `shared_try_new` and the `Spawn`
  statement. The last three yield `Option`. Every other heap operation is infallible under a proved
  capacity precondition. The proof model admits failure at every allocation. Programs
  handle it as an error value, and services map it to a refused request. The interpreter
  can inject failures (`--alloc-fail-at N`, `--alloc-fail-seed S`). No `E-HEAP`
  assumption is added. Rejected: aborting on exhaustion. That needs a new terminating
  outcome outside G-Core and an environment assumption to excuse it.
- **D-174. Drops are elaborated statically. Heap values are affine and OS handles are
  linear.** The front end inserts `Drop` at scope exits, before overwrites and on the
  branch that did not move a value, so no drop flags exist at run time. A `Drop` frees
  memory and nothing else. A struct marked `#[linear]` (std's `TcpStream`, `TcpListener`,
  `File`, `TlsStream`, `Permit`) and the type `Task<T>` must be consumed explicitly. An
  implicit drop of a linear value is a static error. User `Drop` impls are excluded:
  hidden effects at scope exit would be invisible to Core's explicit-effect rule.
- **D-175. No returned or stored references in 0.2.** Lookups return copies, `Option`s of
  clones, or give closure-scoped access (`map.with(k, |v| …)`, `map.with_mut(k, |v| …)`,
  `mutex.with_lock(|v| …)`). Iterators over borrowed collections are not values. `for`
  and the eager slice combinators in `std` cover them. Rejected: lifetimes now. A returned
  `&mut` needs prophecy variables. Adding them at S0, before Core is formalised, is the
  riskiest possible order.
- **D-176. Strings are UTF-8 bytes with an invariant.** `String` is `std` source,
  `struct String { bytes: Vec<u8> }` with the invariant that the bytes are valid UTF-8.
  `str` is the refinement of `[u8]` by the same predicate, usable behind references. A
  string literal is a constant of that refinement, and passing one as an argument is a
  constant borrow (`Arg::Const`), not a copy. Byte strings `b"…"` become `&[u8]`
  arguments the same way. There is no `char` type. Code points are `u32` from `std::utf8`.
  Formatting uses a builder (`w.str("x=")?; w.u64(x)?;`). There is no `format!` and no
  macros. → Q-10.
- **D-177. Struct invariants are aggregate refinements, checked at every write.**
  `struct S { … } invariant |s| P(s)` makes the type a refinement of its record.
  Construction and every assignment to a component owe `refinement` for the whole new
  value. There is no window in which the invariant is broken. Multi-field changes are
  written as one whole-value assignment, `*s = S { a, b, ..*s }`. A struct invariant is
  part of `wf` everywhere: parameters, results, loads and call write-backs. Rejected:
  invariants that hold only at public boundaries. With call-scoped `&mut`, the boundary
  is every call.
- **D-178. 128-bit integers are added. `isize`, `char` and floating point are not.**
  `u128` and `i128` are machine integers with the 0.1 operator rules. Fee and amount
  arithmetic needs them. Recipes whose C compiler provides `__int128` and its overflow
  builtins (clang on every 0.2 host recipe) lower them natively. Other recipes refuse
  them with `C0720`. Floating point stays excluded: the services' JSON rejects floats,
  and their few `f64` uses are metrics. → Q-13.
- **D-179. `partial fn` gives partial correctness, and policy must admit it.** In a
  `partial fn`, loops and self-calls owe no `termination`. Every other obligation is
  unchanged, so every finite execution prefix is fault-free and confined to the declared
  effects and writes, its assertions hold, and the postcondition holds whenever it
  returns. A total function cannot call a partial one. The Ofuda lists every reachable
  partial function. The strict built-in policy has `allow_partial = false`, so a server
  verifies only under a policy that says so. → Q-7. Rejected: an implicit "main may loop"
  rule. A non-terminating entry must be visible in the claim.
- **D-180. Effects become precise, and the host table is reclassified.** Core's `Effect`
  gains `alloc fs net time rand env thread`. `io` keeps console I/O only (`print_*`,
  `print_bytes`, `eprint_bytes`, `read_byte`). Every host operation of ch. 01 §6.4 is
  charged to its proper effect. `os_wipe` and the crypto host operations are pure.
  Libraries that wrote `uses io` for host calls migrate. None of them passed compiler
  acceptance before (U0006), so nothing that passed is invalidated. `[capabilities]` and
  the policy `allow` list accept the seven names.
- **D-181. Intrinsic contracts are trusted, small, per-call and listed.** Each host,
  heap and concurrency intrinsic has a contract in the toolchain's `std::intrinsics` spec
  module. Its digest is part of the toolchain identity, and the Ofuda lists every
  reachable intrinsic with its contract digest. An intrinsic contract MAY promise: the
  range of its result, the extent of what it writes (at most `n` bytes of the buffer it
  was lent, starting at the stated offset), that nothing else changes, the `wf` of what
  it returns, and the logical effect of a heap operation on its `Seq`, value or capacity
  view. It MUST NOT promise anything about the content of the outside world (bytes read,
  time values beyond their range, peer behaviour), success, or a relation between two
  calls, except the identity of the handle it was given. Ukehi treats an intrinsic with
  a contract like any callee, so the whole-program U0006 refusal is replaced (D-200).
  Crypto host operations get uninterpreted spec functions as results. This allows proofs
  of plumbing and determinism, never of cryptographic properties. Rejected: modelling the
  outside world as ghost state. It would make the trusted contracts larger than the code
  they describe.
- **D-182. The service OS boundary is toolchain intrinsics, not per-package native
  transports.** The owner's sibling repositories link Makoto through an emitted C
  interface into native hosts: makoto-net with a C++ OpenSSL TLS 1.3 transport, and
  makoto-tls12 with a proved policy over an OpenSSL binding. For a Makoto service, the
  sockets, TLS records and readiness belong to the toolchain's host runtime. Its sources
  are measured by the recipe, and its components and intrinsic contracts are listed in
  the Ofuda (ch. 05 §11.5). The protocol and policy logic stays proved Makoto: makoto-net's
  `session` and `lines` and makoto-tls12's `policy` port unchanged onto the intrinsics. A
  per-package C++ transport would be `extern` code with no ledger entry and no contract,
  outside the Ofuda. That is exactly the bypass D-25 forbids. Readiness (kqueue, epoll)
  is internal to the runtime and not exposed to Makoto (D-186). The native-host pattern
  remains the sanctioned route the other way: proved kernels called from existing native
  programs (D-192).
- **D-183. The network surface for 0.2.** TCP `listen`, `accept`, `connect`, `recv`,
  `send` and `shutdown` block the calling task until an absolute steady-clock deadline.
  The TLS 1.3 client takes a client certificate and key (mTLS), optional private CA roots
  and ALPN protocols, and exposes the peer certificate's DER for pinning in Makoto (Kasumi
  pins SHA-256). The server can upgrade an accepted stream with a PEM identity,
  optional mandatory client authentication under explicit roots and ALPN in
  server preference order. A failed upgrade invalidates the stream. Handles are runtime-generated
  generation-tagged 64-bit values that never repeat within a process. A stale or forged
  handle therefore fails with `EBADF` and can never reach another task's connection.
  Rejected: raw file descriptors as handles, because reuse after close would let one task
  read another's socket.
- **D-184. The environment is read-only.** `os_env_get(name, buf)` and `os_arg` are
  charged to `env`. `std::env::snapshot()` copies the environment once into an owned
  value, after which lookups are pure functions, so two reads of one name agree by
  construction. Secrets in environment variables are supported and discouraged. → Q-11.
- **D-185. Host targets include macOS arm64 and Linux and Windows x86-64 and arm64.** The musl recipes gain
  the host runtime with epoll as `cc-linux-x86_64-musl/2` and `cc-linux-arm64-musl/2`.
  `cc-macos-arm64/2` uses kqueue. The [Windows recipes](../docs/windows-services.md)
  use freestanding services by default. Both TLS roles and crypto operations require
  an explicitly provisioned static provider on the native host. The Linux host recipes pin mimalloc as the allocator, measured by
  digest, because musl's allocator does not meet the performance goal under contention.
  macOS uses libSystem. → Q-6.
- **D-186. Concurrency is stackful tasks on a worker pool. There is no `async`/`await`.**
  The runtime runs a fixed pool of worker threads, each with a run queue, a timer heap and
  a kqueue or epoll reactor. A blocking intrinsic suspends the calling task, not its
  thread. Tasks are spawned with `Spawn` and joined with `task_join`. Cancellation is
  cooperative: `task_cancel` makes the target's next blocking call return `ECANCELED`.
  The services' 1,602 `async fn`s port as ordinary functions with their `.await`s
  removed. Core gains no coroutine construct, so S1 does not have to formalise one.
  Rejected: `async`/`await` lowered to state machines. Function colouring, a
  continuation-passing transform in the trusted back end and new Core nodes buy a
  smaller per-task footprint, which these services do not need. Also rejected:
  hand-written poll state machines behind a trait, unusable at 1,602 functions. Task
  stacks are virtual reservations with guard pages, so `E-STACK` covers them.
- **D-187. Data-race freedom follows from the type rules.** `Spawn` moves owned operands
  only: no loan crosses a task boundary, and Core's references-only-as-parameters rule
  makes this checkable on Core. `Shared<T>` gives only shared loans. The only interior
  mutability is `Mutex<T>` and `Atomic<T>`, implemented by the trusted runtime. Every
  0.2 type is therefore safe to send and to share, and `Send` and `Sync` are not language
  concepts in 0.2. The claim for a concurrent program: under every interleaving the
  runtime permits, each task's execution satisfies G-Core for its functions. Ukehi never
  holds a fact about a `Mutex` content or an atomic value. A `Mutex` has no logical
  value, and each lock or atomic access yields fresh symbols.
- **D-188. Locks are closure-scoped, and their invariant is a refinement.** `WithLock`
  runs a callee with `&mut T` to the mutex content. The lock invariant is the refinement
  of `T`, so the callee's ordinary `refinement` obligations preserve it and no new
  obligation class exists. The lock callee must have effects ⊆ {`alloc`}: no blocking, no
  I/O, no nested lock. With totality, every lock is therefore released after finitely
  many steps, and **mutex deadlock freedom holds by construction**. Waiting is done with
  `task_park` and `task_unpark` outside any lock. Channels, semaphores, `oneshot` and
  `JoinSet` are verified Makoto in makoto-tokio. Deadlock freedom of channels, joins and
  semaphores, and every liveness and fairness property, are **not** claimed in 0.2.
  Rejected: guard values, which are stored references, and lock-order obligations, which
  are roadmap 0.5 with ghost state.
- **D-189. Atomics are sequentially consistent integers with a refinement.** `Atomic<T>`
  holds an integer type or a refinement of one. Stores and compare-exchange operands must
  satisfy the refinement, and loads return a fresh `wf` value. `fetch_add` is
  `atomic_fetch_add_wrap`, spelled as a `%` operation (D-18). Checked increments are a
  compare-exchange loop in `std`. Relaxed and acquire/release orderings are excluded.
- **D-190. The framework packages are Makoto source over the intrinsics.**
  makoto-tokio (package `tokio`) provides spawn and join, `JoinSet`, `mpsc`, `oneshot`,
  `Semaphore`, `Notify`, deadlines, `sleep`, `interval`, `select` over channels and
  timers, `TcpListener` and `TcpStream`. makoto-actix-web (package `actix_web`) provides
  `HttpServer` (listener plus one task per connection on the worker pool), `App` with a
  route table of contracted handler functions, scopes, extractors as functions, JSON
  bodies, middleware as function values, CORS, default headers, error handlers and body
  limits. makoto-serde-json (package `serde_json`) provides a bounded tokenizer, a value
  tree, exact-object decoding and a canonical writer. There are no derive macros: codecs
  are written by hand or emitted by an untrusted generator whose output is checked like
  any source. Package `X` lives in repository `soramitsu/makoto-X`, with underscores
  written as hyphens.
- **D-191. Kasumi needs HTTP/2, gRPC and protobuf.** The Kasumi client protocol is tonic
  gRPC over TLS 1.3 with mutual authentication and certificate pinning. The library plan
  therefore includes makoto-h2 (client), makoto-grpc (unary client), makoto-prost and an
  untrusted `.proto` to Makoto generator, before makoto-kasumi-client. → Q-12.
- **D-192. The emitted C interface is the sanctioned incremental route from Rust.** A
  proved kernel is exported with `makotoc emit-c --library` and `--header` (ch. 05 §3.1).
  `makotoc emit-rust` generates a binding crate whose safe wrappers take `&[T]` and
  `&mut [T]`, so Rust's borrow checker discharges the separation requirement. 0.2 exports
  only monomorphic, total functions with effects ⊆ {`io`, `alloc`}, plus generated drop
  functions for returned heap values (D-201). The host process does not run the Makoto
  runtime.
  The claim is G-Core for the kernel under its precondition. The Rust caller's
  precondition is unchecked, and the binding is not a certified ABI, which stays in 0.3.
  The binding crate documents both.
- **D-193. New profile identities.** The native profile is `makoto-linear/4`, with
  portfolio `linear-elimination/4`. The Lean profile is `saniwa/0.2`, with a new prelude.
  The Ukehi rules are version 2. A 0.1 program keeps its Core digest (D-165), and its
  goals are those of rules version 1 with the new rule version in the base. Evidence is
  therefore re-produced. A locked rebuild of a 0.1 Ofuda still needs the 0.1 compiler.
- **D-194. Capabilities are named effects only.** `[capabilities]` and the policy `allow`
  list take `io alloc fs net time rand env thread`. Parameterised capabilities (host
  allow-lists, path prefixes) are not in 0.2. → Q-8.
- **D-195. No mutable statics.** `OnceLock`, `lazy_static` and global caches become state
  built at start-up and passed down in a `Shared` value. Constants remain.
- **D-196. Console output takes byte slices.** `print_bytes(&[u8])` and
  `eprint_bytes(&[u8])` (`io`) replace the literal-only `print_str` for services. Their
  intrinsic contracts promise nothing beyond the 0.1 output rule. `E-IO` covers both
  streams.
- **D-197. The interpreter runs concurrency deterministically and refuses the outside
  world.** It runs `alloc` and `thread` programs on one thread with a seeded scheduler
  that may switch at every blocking or yielding point. `time`, `rand` and `env` read a
  world file (`--world FILE`). `fs` and `net` are refused, and such tests run native.
- **D-198. The incremental port order.** The first ported code is kernels and offline
  tools (the porting map's tranches T1 to T5). They need only F1 and 128-bit integers,
  and parts of F2 and F3. The services follow, smallest first (operator gateway, KYC
  vault, Core, FI Core), once makoto-actix-web, makoto-reqwest and makoto-kasumi-client
  pass. Rust stays in production until a service replays the same corpus.
- **D-199. Excluded from 0.2, each refused by name:** `dyn Trait`, `async`/`await`,
  returned or stored references, lifetimes, raw pointers, `trusted fn`, `extern fn`,
  floating point, `char`, `isize`, macros, user `Drop`, associated types and constants,
  blanket impls, specialisation, mutable statics, scoped tasks that borrow, relaxed
  atomics, parameterised capabilities, C exports that
  are generic or partial, take heap parameters, or use effects beyond `io` and `alloc`,
  nested modules, and the 0.1 exclusions not lifted by ch. 09 §1.
- **D-200. `U0006` is lifted by three Ukehi rules and a closed contract table.** The rules
  are: per-record contract lookup in `std::intrinsics` (`U0007` without one); the ordinary
  call rule; and per-function generation, so an unused dependency function no longer
  blocks a program. That is all (ch. 04 §9.12). Every host contract follows H1–H6: no
  preconditions, because the runtime validates every argument and returns a negative code
  without writing; one result-range clause; each lent buffer treated as a subslice loan
  of a stated window with unconstrained new content; determinism of the eight pure crypto
  records (six algorithms) as the only cross-call fact; nothing about the world; `os_wipe` unchanged.
  Ukehi refuses a contract outside these shapes (`U0008`). The table covers all 31 host
  operations of 0.1 and the 12 new ones. The runtime is ported to the two Linux recipes
  (`getrandom(2)` for `os_random`) and keeps each contract there. A conformance suite
  checks every `mk_os_*` function against its contract on each recipe. The 128-entry
  handle table becomes `[runtime] max_handles`, by default 65,536, with generation-tagged
  handles. `os_read` and `os_write` take files only, so network I/O is always charged to
  `net`. Rejected: keeping per-call preconditions on buffers. They would add goals at
  every I/O site for a check the runtime makes anyway, and would make memory safety rest
  on proofs that a 0.1 caller could not supply. A program under rules version 1 keeps
  `U0006` unchanged, so no 0.1 goal or digest moves.
- **D-201. The emitted C interface keeps its 0.1 symbols and layouts.** Kernels are being
  ported now through `makotoc emit-c --library` and `--header`, called from C and Rust.
  The 0.2 toolchain emits a byte-identical header for a package whose exported signatures
  use only 0.1 types and effects ⊆ {`io`} (fixture X-1). 0.2 adds `u128`/`i128`, payload
  enums, tuples and owned heap results, released through `makoto_<pkg>_drop_<T>`. That
  namespace cannot collide with function symbols or type names. In library mode the heap
  uses the embedding process's C allocator. Generic kernels are exported through
  monomorphic wrappers. Heap parameters, host effects other than console `io`, `thread`
  and partial functions are refused (`C0722`) until the certified ABI of 0.3. `emit-rust`
  generates the binding crate. Hand-written bindings stay valid. Rejected: per-function
  `_free_<k>` names, which can collide with a user function named like `f_free_0`.
- **D-202. Instance proofs are shared by content, never by argument.** D-166 stands:
  every instance's goals are regenerated and replayed in every build. Cost is controlled
  only by untrusted producer rules (ch. 05 §11.10). The witness key drops the program base
  digest and the obligation identity, and keeps the goal and its transitive definitions,
  so a goal shared across instances, programs and edits is searched once. Further rules:
  a seeded store of `std` witnesses, sibling-instance replay first, `saniwa` scripts keyed
  per generic item, and per-item instance reports with `W0921`. Instance identities use the
  canonical instance name, so they are stable (ch. 04 §9.13). Rejected for 0.2:
  verifying a generic body once with abstract type parameters. It needs a trusted
  argument that one proof covers every instance, which belongs with S1 and roadmap 0.4.
- **D-203. Native checker work is part of each feature, and the gate is native-only.**
  Measured on 2026-12-10: under `makoto-linear/3` with Lean absent, only 2 of 57 catalog
  libraries pass outright. Open obligations come from nested quantifiers, non-linear
  arithmetic and known-answer `assert`s. `makoto-linear/4` therefore gains, with
  the features: tag and projector variables, disjointness case splits, list
  read-over-write and splice rules, McCormick product bounds with constant bounds
  (needed for `u128` fee and amount products), and map and set read-over-write rules
  (needed for `HashMap` views). Contracts are written so that their facts stay
  quantifier-free (window splices, not `∀` frame clauses). Trait laws are used by explicit
  lemma calls. All seven acceptance packages must pass with the Lean installation hidden
  and no open obligation (ch. 09 §7, item 4). A feature that only parses is not
  delivered.
- **D-206. Host additions for service ports: process hardening, opens that follow no
  symlink, and file mode and owner.** Two operations are appended to the 0.2 host table
  and `os_open` gains two modes, so no existing operation, tag, table position,
  contract or record layout changes (ch. 01 §6.4, §8.11).
  `os_harden_process() -> i64` is charged to `env`: it changes only the process's own
  attributes and only restricts them, and `env` already describes the process. On
  Linux it sets `RLIMIT_CORE` to 0/0 and `PR_SET_DUMPABLE` to 0 and reads both back. It
  returns 0 only when the kernel holds both. On every other host it changes nothing
  and returns `-ENOTSUP`. Whether to run unprotected stays the caller's decision.
  `os_file_stat(h, out) -> i64` (`fs`) writes the mode with its type and permission
  bits, the owner, the group, the effective ids, and the device, inode and link
  count of a file, directory or lock handle as 64 bytes. It is a new operation because
  the 64-byte layout of `os_file_snapshot` is fixed. Modes 6 (regular file) and 7
  (directory) of `os_open` follow no symlink in any component. Linux uses `openat2`
  with `RESOLVE_NO_SYMLINKS`. On `ENOSYS` or `EPERM` it falls back to a walk from `/`
  that opens each component relative to its still-open parent with `O_NOFOLLOW`.
  macOS uses the same walk, so the fallback runs on the development host. The path
  must be absolute and canonical, so the object opened is the one the path names.
  Modes 6 and 7 returned `-EINVAL` before, which the unchanged `os_open` contract
  already allowed. The contracts keep H1–H5 (ch. 04 §9.12): a status range,
  `result = 0` or `result = 64`, the window `[0, 64)`, and no clause about the values
  read. The interpreter refuses all three (`K0507`). Windows implements modes 6 and
  7 with a [handle-relative walk](../formal/native/windows/FileIO.md#opening-without-links)
  from a trusted drive root. Process hardening and POSIX file metadata still
  return `-ENOTSUP` on Windows. Rejected: a new effect for
  process attributes (no manifest could grant it without a language change);
  reporting success where hardening is unavailable, or doing only part of it (a
  service could not tell); lengthening `os_file_snapshot`; and opening by
  `O_NOFOLLOW_ANY` on macOS, which the tests use only as an independent check.
- **D-207. A package is charged only for the `std` functions it reaches.** Kamotsu links
  one set of `std` modules for the whole 0.2 source graph (ch. 05 §11.4). A package
  therefore also links the modules that only a sibling dependency imports. Komainu
  checked every linked function against the package's own grant, so a library that
  allocates nothing failed with `E0701` on `std::string` once a sibling imported it.
  The outcome depended on the shape of the graph. Now a function of a carried `std`
  module is charged to a package (the `E0701` check and the `used` set) only when a
  function outside the carried modules reaches it by calls. Closures and function
  values are direct calls in Core (D-165), so the call graph is complete. Nothing is
  weakened: a caller must declare every effect of what it calls, so a reached
  allocating `std` function still makes its caller need `alloc`. Every linked function
  is still elaborated, validated and proved. Functions of ordinary dependencies are
  still all charged (ch. 01 §5.2). When `std` itself is checked, all of its functions
  are charged. Rejected: selecting `std` per package. Each package would then see a
  different `std`, and the one checked copy per graph that §11.4 requires would be lost.
- **D-208. `os_tls_client` trusts exactly its `ca_pem`, which must be non-empty.** An
  empty `ca_pem` selected OpenSSL's default store (D-160), which `SSL_CERT_FILE` and
  `SSL_CERT_DIR` name. A missing or empty roots file in a service's configuration then
  widened trust from the pinned authority to whatever the environment pointed at,
  without any error. Now an empty `ca_pem` is `-EINVAL` and closes the socket, on every
  host. The contract already allowed every negative result, so no proof changes, and no
  library depended on the old behaviour (tokio and reqwest refuse empty roots before the
  call). `os_tls_verified` keeps the default store: it is the operation that asks for
  it by name. `os_tls_server` is unchanged: there an empty `ca_pem` means no client
  authentication, which callers use. Rejected: loading a fixed system file in place of
  the default store (still not the pinned authority, and not portable), and refusing an
  empty `ca_pem` in `os_tls_server` before a separate operation for servers without
  client authentication exists.
- **D-209. A TLS peer is named only by its subjectAltName, and wildcards are whole
  labels.** `os_tls_verified` and `os_tls_client` called `SSL_set1_host` with OpenSSL's
  default flags, which fall back to the subject CN when the leaf has no DNS
  subjectAltName and accept a partial wildcard such as `f*.example.test`. Both runtimes
  now set `X509_CHECK_FLAG_NEVER_CHECK_SUBJECT | X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS`
  before naming the host, as RFC 9525 §6.3 and the CA/Browser Forum rules require and as
  rustls-webpki does. IP addresses are unchanged (subjectAltName `iPAddress` only, as
  before). The change refuses more peers and accepts none it refused, and every
  operation's contract already allowed the failure, so no proof changes. It applies to
  programs of both profiles built with this toolchain. Rejected: keeping the defaults
  and leaving the check to libraries (tokio and reqwest each re-implement it, and any
  other caller would get the weaker rule).
- **D-210. A TLS server either authenticates clients against a nonempty CA or says that it
  does not.** `os_tls_server` read an empty `ca_pem` as "request no client certificate",
  so an empty or missing CA file turned mutual TLS off without any error. Now an empty
  `ca_pem` is `-EINVAL` and closes the socket, and the 0.2 host table gains
  `os_tls_server_no_client_auth(handle, cert_pem, key_pem, alpn, deadline_ms) -> i64`
  (`net`, appended after D-206's two, so no position, tag or contract moves) for a server
  that authenticates no client, as rustls's `with_no_client_auth`. Its contract is the
  status range of `os_tls_server`. A caller that passed an empty `ca_pem` on purpose (tokio's
  `tls_server_no_client_auth` is the one known) must move to the new operation before it is
  built with this toolchain; the frozen toolchain does not know the new operation, so the
  move and the toolchain change go together. Rejected: a flag argument on `os_tls_server`
  (changes a released signature) and keeping the empty-CA meaning (the failure is silent).
- **D-211. `os_tls_verified` uses a fixed trust source independent of the environment.** D-160 made its
  trust store OpenSSL's default store, chosen at run time through `SSL_CERT_FILE` and
  `SSL_CERT_DIR`. Whoever controls a service's environment could then add an authority to
  what a verified upgrade trusts. On macOS and Linux it now loads exactly `cert.pem` in the
  directory compiled into `libcrypto` (`X509_get_default_cert_file`, with
  `X509_STORE_load_file`), and a missing file trusts nothing. Programs that trust a private
  authority name it to `os_tls_client`. The contract is unchanged (a status), so no proof
  changes. The Windows runtime uses Windows ROOT through the OpenSSL store loader.
  This uses the existing system roots without requiring a separate file or any
  environment configuration. Store failure leaves verification unsuccessful.
  Rejected: refusing `os_tls_verified` altogether (it is a 0.1
  operation), and keeping D-160 (the environment widens trust without any error).
- **D-212. `#[clear_registers]` clears the caller-saved registers at a function's
  returns.** A secret-handling entry point (p256's signing and key entries are the first
  users) leaves key-dependent values in scratch registers that its caller may spill. An
  exec function definition may carry `#[clear_registers]`; Core records it as
  `clear_registers` (omitted when false, so no other digest moves) and the C back end emits
  the function `static __attribute__((noinline, disable_tail_calls,
  zero_call_used_regs("all")))` in checked and release builds. It has no logical meaning
  and changes no obligation. It cannot be silently lost: it excludes `#[inline(always)]`,
  the function is never inlined (inlining would drop the clearing) and makes no tail calls
  (p256 without its stack scrub showed that a tail call clears before the callee runs and
  the callee returns uncleared), the recipe's translation-unit screen accepts only that
  exact prefix, and the unit carries a guard that stops the C compiler unless it is clang
  with both attributes on x86-64 or AArch64 (clang accepts the attribute for 32-bit ARM and
  clears nothing). It does not clear memory, the stack or callee-saved registers (those are
  restored to the caller's values), nor the upper halves of AArch64 `v8`–`v15` or x86-64
  `ymm`/`zmm`. Rejected: clearing in a C wrapper around the call (the wrapper's own spills
  remain, and the callee may be inlined into it), and a per-library compiler flag (not
  visible in Core, so a build could drop it unnoticed).
- **D-213. A stream can turn off Nagle's algorithm.** The Rust services' gRPC and HTTP
  clients and servers set `TCP_NODELAY`; the host runtime had no way to. The 0.2 host table
  gains `os_tcp_nodelay(handle, on: u8) -> i64` (`net`, appended after D-210's, so no
  position, tag or contract moves) for a connected stream, plain or TLS. Its contract is a
  status. Streams keep Nagle's algorithm on unless a program asks, so existing programs do
  not change. Rejected: setting it on every stream in `os_connect` and `os_accept` (it
  changes every existing program's traffic), and a general socket option call (a wider
  surface than any port needs).
- **D-214. Unix stream sockets, and a stat by path.** The Kagemusha issuer talks to its
  attestation worker over a private Unix socket and checks the socket file's owner, mode,
  device and inode before and after the exchange. The 0.2 host table gains
  `os_unix_connect(path, n, timeout_ms: u32) -> i64` (`net`) and `os_path_stat(path, n, out)
  -> i64` (`fs`), appended after D-213's. Both take a canonical absolute path with no
  symbolic link in any component, the last included, through the walk of `os_open` modes 6
  and 7. `os_path_stat` writes `os_file_stat`'s eight words, so a path checked before an
  open or a connection compares word for word with a handle checked after. It describes a
  socket, which cannot be opened, without opening anything. `os_unix_connect` returns an
  ordinary stream handle. macOS has no public `connectat`, so the socket is connected by
  name between two link-free checks that must find the same device and inode. A process
  that can write to a directory on the path could redirect the connection between the two
  checks; the caller's owner-only parent leaves that to the owner and root. Windows
  returns `-ENOTSUP` for both. Rejected: a listening call (no port needs one), a peer
  credential call (the issuer checks the socket file, as the Rust service does), size and
  times in `os_path_stat` (a program that reads a file opens it and asks
  `os_file_snapshot`), and connecting through `/proc/self/fd` on Linux only (it would
  differ by platform and could not be run here).
- **D-215. A task can wait for a stop signal.** actix-server stops gracefully on SIGTERM
  and at once on SIGINT or SIGQUIT. The ported servers already stop gracefully when their
  `stop` is called, but nothing in the runtime could notice a signal, so SIGTERM ended a
  shipped binary at once. The 0.2 host table gains `os_signal_wait(timeout_ms: u32) ->
  i64` (`env`), appended after D-214's. It returns the number of the next stop signal (2,
  3 or 15), `-ETIMEDOUT` when the time passes, or `-ECANCELED`; 0 does not wait. The
  first call installs one handler for the three signals, kept for the life of the process.
  The handler only writes the number to a non-blocking pipe, which the waiter reads
  through the task runtime, so a waiting task holds no worker. Each signal is reported
  once, to one waiter, in arrival order; the program decides what each means. `env`,
  because a stop request comes from the process's environment, as its arguments do.
  Windows returns `-ENOTSUP`. Rejected: a separate install call (a first wait with
  timeout 0 installs without waiting); a caller-chosen signal set (the three of
  actix-server are what the services need, and handlers for others would change what
  the process does on them); `signalfd` on Linux (every thread would have to block the
  signals, the runtime's included); broadcasting a signal to every waiter (a stop
  request needs one consumer); leaving a signal ignored at start ignored, as shells do
  for background jobs (tokio, under actix-server, registers through
  signal-hook-registry, which installs its `SA_RESTART` handler whatever the previous
  action was; the port keeps that behaviour).
- **D-217. TLS releases on macOS and Linux link one static OpenSSL that the compiler
  names.** A release that needed TLS or OpenSSL-backed cryptography was refused on both
  systems (`K0102`): the installed OpenSSL has no fixed content, was built for the macOS
  it was installed on, and imports the dynamic loader and other functions no recipe
  permits. Linux had no OpenSSL input at all, so a TLS program could not even be built
  there. Now `MAKOTO_UNIX_CRYPTO` names a directory with OpenSSL's headers, its two static
  archives and a `provider.lock`, and the recipes `cc-macos-arm64/3`,
  `cc-linux-x86_64-musl/3` and `cc-linux-arm64-musl/3` link it. The source pin is the one
  the Windows provider uses. A program that links no TLS or cryptographic operation keeps
  recipe `/2` and its bytes. The lock alone would let anyone who can write the directory
  substitute an archive and write a matching lock, and an approval given afterwards would
  say nothing about where the archive came from. So a release also requires that the compiler's
  embedded list, `unix-providers-qualified.txt`, names the lock digest. The list proves
  equality with recorded bytes, not their origin: the record rests on who built the
  provider and on anyone's rebuild. It starts empty, and TLS releases stay refused until a
  provider has been built twice from the pinned source with equal bytes and entered.
  Entering one changes the toolchain identity, so it precedes a freeze. Checked builds on
  macOS keep the installed OpenSSL; on Linux they use the provider, listed or not. The
  trust store of `os_tls_verified` is then `/etc/ssl/cert.pem`. The provider keeps
  OpenSSL's assembly, unlike the Windows one: the portable C code is slower, and its AES
  reads tables at positions that depend on the key. Rejected: the installed OpenSSL in a
  release (above); adding blst (the gateway, which needs these releases, uses TLS only);
  widening `/2` (certificates that name it would change their meaning); the dynamic
  OpenSSL of a Linux host (it breaks the static closure); a list outside the compiler, or
  a setting to add to it (whoever controls the environment could name their own archive);
  cross-building the Linux recipe on macOS (the verifier rebuilds with the same measured
  tools).
- **D-219. The toolchain emits no Rust.** The repository keeps no Rust, and generated
  Rust counts. `makotoc emit-c --inline-rust` is gone with its table of inlinable
  definitions, and the `makotoc emit-rust` of D-192 and D-201 is withdrawn before it was
  built. A host in any language calls the C interface of `emit-c --library` and
  `--header`, which keeps its symbols and layouts. Rejected: keeping the inline output
  because a call then costs nothing (it needs a second emitter for another language, whose
  compiler would join the trusted base, and nothing outside the compiler's own tests used
  it any more).
- **D-220. Conformance is judged by the Makoto toolchain.** Chapter 06 §5 and chapter 09
  §7 required `cargo build --workspace` and `cargo test --workspace` without warnings.
  Those crates are gone (D-219). The first item is now that the toolchain builds from its
  stored snapshot (`toolchain/bootstrap.sh`), which reproduces the snapshot itself, and
  that `toolchain/check-tools.sh`, `toolchain/commands/check.sh` and
  `toolchain/package-tests/check.sh` pass. Their expected results were recorded with the
  last Rust toolchain, and `corrections.awk` in each directory names every line that
  differs from it with the reason. No other item of either list changes.
- **D-221. The proof about the Rust certificate writer is a record.** For the writer of
  revision `48cecfbf` an audit expanded the derived serde implementations and proved in
  Lean that the output for every typed certificate is the canonical byte sequence of the
  independent encoder. The crates and their locked dependencies are gone (D-219), so that
  audit cannot run again. Its result describes that revision only. The writer and decoder
  of `toolchain/nativeproof` are compared with the independent typed reader and encoder
  on 1,405 accepted and refused byte strings, 198 encodings and 1,393 decoder inputs over
  51 selectors, and the string writer on all 1,112,064 Unicode scalars. Cases are weaker
  than a theorem, so the same theorem was required for the Makoto writer and is proved:
  over a model lifted from the source of `np_cert` and its helpers, the output for every
  typed certificate is the canonical byte sequence. A second theorem shows that every
  record the decoder accepts is the record of a typed certificate. Both assume that
  reservations of memory succeed and that lengths stay below 2^64, and the second one that
  `cert_json::parse` returns valid UTF-8 strings and distinct keys, which is tested and not
  proved. No theorem says that every canonical text is accepted. All 31 changed copies of
  writer and decoder are refused or lose the proof. A wrong writer cannot make a false goal
  pass, because the verifier decodes the bytes and replays them.

## Release verification

- **D-204. Review the complete sealed specification with detached signatures.**
  One canonical subject binds the set of module digests and the policies of the
  linked closure. Signing modules individually would let a removed module drop
  out of the quorum. The operator chooses the trusted keys. Each release and
  verifier checks the signatures over its own snapshot. The pinned
  `ed25519-dalek` 2.2.0 dependency with default features disabled supplies strict
  signature verification. This adds a dependency to the policy trust base.
  It avoids a custom verifier and host-specific cryptographic command execution.
  It has no role in arithmetic witness replay. The compiler holds no signing keys.
  The driver requires at least one trusted signature by default. Only an explicit
  `--unreviewed` rehearsal can use a zero threshold, and only when every policy
  permits it. Separate invocations never inherit a rehearsal decision.
- **D-205. Check linked Windows entries in a separate machine audit.** The
  release gate exports the verified PE, Ofuda and strict verifier result
  for each `--unreviewed` fixture rehearsal. Trusted hosted runs attest a
  manifest of those inputs for each target. Specification approval remains
  a separate decision under D-204.
  The audit checks the canonical Core bytes against the digest in the verified
  Ofuda. Lean checks that the complete JSON tree serializes to those bytes,
  decodes the executable declarations from that tree and evaluates the
  supported Core fragment. It compares the result with a machine model that
  loads the exact PE bytes, decodes each instruction it reaches and executes
  the linked runtime. The kernel checks bounded execution and uniqueness.
  Unsupported operations and exhausted bounds leave the proof open.
  The source verifier, receipt reader, Lean encoder and decoders, fragment
  semantics, ISA and OS models, audit driver and Lean kernel remain trusted.
  The installed compiler keeps the S0 rebuild rule and needs no Lean installation.
  [Scope and reproduction](../formal/native/windows/README.md)

## Function learning

- **D-206. Fit candidate function bodies offline.** Kamotsu uses the local
  `makoto-learn` crate to fit and select models and emit ordinary Makoto source.
  The crate has no dependencies. This keeps model selection separate from the
  compiler's proof rules and avoids adding a training runtime to applications.
  Accepting a candidate from a sample score alone would allow a well-fitted
  function to break its specification on unseen inputs. Kamotsu therefore checks
  the package before and after fitting and preserves the sealed specification.
  For latency selection it times verified candidates using the native backend
  and checks native results against the interpreter. Static selection remains
  available when a reproducible ranking is needed. The timing report carries
  no proof authority.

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
- **Q-6. A vendored allocator in the Linux host TCB.** D-185 pins mimalloc into the Linux
  host recipes for performance. That adds about 10K lines of C to the trusted runtime.
  The alternative is musl's allocator, which is smaller and slower under contention.
  The performance gate of ch. 09 §6 will measure both.
- **Q-7. Default policy for partial functions.** The strict built-in policy refuses a
  partial entry point (D-179), so every server needs a verifier policy with
  `allow_partial = true`. Keep this fail-closed default, or admit `partial` for entry
  points and spawned tasks only?
- **Q-8. Parameterised capabilities.** Least privilege for services would grant
  `net` only to named hosts and ports and `fs` only under named directories. This is
  runtime enforcement plus manifest and policy syntax. It is not in 0.2.
- **Q-9. Start S1 in parallel.** 0.2 grows the S0 base (D-164). S1 work on the 0.2 Core
  can start as soon as ch. 03 §6 is frozen. Staffing it now shortens the window in which
  the services run on an S0 front end and S0 Ukehi.
- **Q-10. String formatting syntax.** A builder API (D-176) covers the services' 2,035
  `format!` calls verbosely. A built-in interpolation form desugaring to builder calls is
  a front-end feature with no Core change. Should it be added in 0.2?
- **Q-11. Secrets in environment variables.** The Rust services read `IROHA_PRIVATE_KEY`,
  JWT and CloudKit signing keys and the KYC key ring from the environment. Makoto
  supports this (D-184). Should the port require owner-only key files instead?
- **Q-12. Kasumi's wire protocol.** A Makoto Kasumi client needs HTTP/2, gRPC and
  protobuf (D-191). An HTTP/1.1 JSON endpoint on Kasumi's data plane would remove three
  libraries from the critical path. Kasumi belongs to the owner.
- **Q-13. Floating point.** No ported service path needs `f64` except metrics.
  Confirm that metrics may use fixed-point integers.
- **Q-14. Known-answer tests.** 394 of the 1,056 open obligations in the catalog sweep are
  `assert`s in `#[test]` functions over hash, MAC or cipher vectors. Closed evaluation
  within the checker's budget cannot discharge them. Should `#[test]` functions gain a
  run-time `expect(cond)`, which raises no obligation, fails the test when false, and is
  refused outside tests? It changes no claim about the program, because tests are not
  part of the release. It does change the 0.1 reading that every test assertion is
  proved. Until decided, vectors go in differential harnesses (`conformance/`).
