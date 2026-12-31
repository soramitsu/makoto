# Soundness of native dependent replay

**The implementation proof is open.** The independent checker derives
typing and semantic validity from traces of the small kernel in plain
and certificate modes, the archive and the joint reader. The reader
traces now carry an active name table from the empty state through
parsing, declarations and requests. Each request is tied to a source
interval. The missing implication is from successful production
execution on the original bytes to traces satisfying the stated
representation and checking assumptions.

## Replay

From the repository root, with the system C11 compiler available, run

```sh
PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh metatheory
SANITIZE=1 PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh metatheory
PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh dependent
```

[The driver](../../examples/learn-reciprocity/check.sh) uses a Makoto
seed or builds one from the pinned snapshot. [The tests](../../examples/learn-reciprocity/meta-test.sh)
translate selected source, combine the derivations in dependency order
and supply a separate sequence of required conclusions. No theorem
archive, Lean toolchain, learner, network, package profile or Ofuda is
involved. `check.sh native` separately checks the number theory library
with the production checker. A pass there does not discharge a soundness
obligation.

### Verification record

Normal replay and replay under AddressSanitizer and UndefinedBehaviorSanitizer
each checked 1,697 theorems and 813 required conclusions. Each rejected
293 invalid inputs, including changed source operands, altered
mathematical rules, malformed frames and invalid proof terms. The reader
tests include changing the active count, cursor restoration, the stored
theorem handle, the graph index, the sort field and the phase gate.
The theorem count gives no measure of production path coverage.

Both runs used frozen source copies, Apple Clang 21.0.0 on ARM64 and
the same Makoto seed built from the pinned C11 snapshot. Its decompressed
source SHA-256 was
`fa4615810013fe8c64c34a7f086516379d615c5bc3535dd7cb5789194edc630f`.
The driver checks the snapshot when there is no existing seed executable.
The digest identifies the bootstrap input. The HOL checker still reads
and verifies every derivation.

The separate [dependent tests](../../examples/learn-reciprocity/kernel-test.sh)
accepted the closed identity twice in one request section and rejected
68 invalid certificates. The plain-mode tests accepted a theorem with
no requests and an interleaved stream with three checks. They rejected
six invalid streams, including a forward reference and an alias of a
sealed handle registered as a definition.

## Where to start reviewing

| Path | Main checked conclusion | Input still required |
| --- | --- | --- |
| Small, plain | [PoPlainSound](meta/plain-sound.goal) proves validity of the final table, existence of a checked theorem and validity of checks at their command-time signatures. [PoEvery](meta/installed.goal) recovers the checked bodies for selectable names. | [PoRun](meta/plain-loop.proof), a reachable starting arena and compact layout and decoding laws. A stream may have no check commands. |
| Small, certificate | [PySound](meta/prefix-sound.goal) derives a nonempty functional log, source intervals, typing and membership for every request. [MtCertificate](meta/certificates.goal) gives a separate provenance result for the underlying certificate relation. | [PyRun](meta/prefix-loop.proof), the same initial arena and representation premises, including traces of inference, head reduction and checking. |
| Archive | [KtBodies](meta/archive-typing.goal) types every ordinary and theorem body. [MaSound](meta/archive.goal) derives validity of the final table and excludes a closed derivation of falsehood. | `MaLoop` for typing. Semantic validity also requires initialization, boundary and family checks, and proofs that these checks justify the extra rows in the starting signature. |
| Joint | [JpArchive](meta/joint-prefix.goal) combines archive typing with the three reader loops. [PjrReadback and PjrNoFalse](meta/joint-requests.goal) recover the source bytes, prior check, typing and membership and exclude an absurd request. | `MaAccepted` and the archive premises above, [JpGraph](meta/joint-prefix.proof), `JpCode` and layout laws. The trace includes the graph records and successful checks on those rows. |

These statements quantify over successful traces. The independent
checker does not execute the production kernels. For example,
[PqNonempty](meta/requests.goal) proves that the trace log includes
ordinal zero and that the ordinals below the final count select unique
rows. It still takes a trace. A proof that the executable constructs
such a log must also account for the actual storage behind each row.

### From the name array to the declaration history

[PtCall](meta/parser-state.proof) indexes a recursive parse by both
endpoints of the cursor, active count, name table and arena. A binder
may overwrite a stale row. Popping it need only restore the count.
[PtCursorFrame and PtRestored](meta/active-results.goal) prove cursor
progress and preservation of earlier rows. [PtUnique](meta/active.goal)
identifies the stack reconstructed from a packed prefix with the one
used by a lookup. [PtProject](meta/parser-state.goal) then derives the
context-indexed parse by following nested writes, pops and lookahead.

For a compact declaration, [PyRead](meta/prefix.goal) derives name
freshness from the failed lookup. It threads the table through parsing
the type and the body, then proves that installing the new entry
extends the history. [PyBodyRun](meta/prefix-body.goal) derives the
body allocation path, including blank memo slots on new rows.
[PySortProp](meta/decl-sort.goal) transports the result of the sort
probe through that allocation. These results use modeled inference and
head calls, the sort decoder and the layout conditions on row operations.

In certificate mode [PyPrefix and PyProject](meta/prefix-loop.goal)
derive the library and proof sections, their parse return relation
and the packed history at the request boundary. [PyReady](meta/prefix-sound.goal)
uses [PyReach](meta/prefix-memory.goal) for both sections to derive
arena reachability at that boundary. In plain mode a check may precede
a later definition. [PoProject](meta/plain-loop.goal) retains the
signature at each observation. [PoSound](meta/plain-check.goal)
interprets that check, and [PoVerify](meta/installed.goal) uses
weakening to type a previously checked proof in the final signature.
`PoVerified` is existential. It exhibits an earlier check at a fresh
name and a proposition still in the signature. For a selected handle
`PoPublished` also gives `MnCut`, which identifies its insertion.
The proof does not recover that declaration's byte span or prove that
the opaque row in the production arena stores exactly that type.

### How the request proofs connect

For a command `(check name type)`, the source grammar describes the
term between the end of the name and the closing parenthesis. It has
no arena handles. [PrResult](meta/parse-values.goal) proves by induction
on recursive parse calls that the returned handle is live, decodes
to a term of that grammar and preserves earlier live decodings. This
also covers the loop that builds a left-associated application one
argument at a time. [PsCursor](meta/grammar-cursor.goal) projects that
derivation to the earlier cursor proof, which supplies the bounds.

* In the small kernel, [PqStable](meta/requests.goal) preserves the
  type handle through inference and head reduction. `PqAdvance` uses
  the name slice to search the packed history and appends the body and
  type handles with their decoder and check state. `PqSound` applies
  the independent typing rules and their interpretation to this row.
  No arbitrary parse return relation is supplied for a request.
* The joint reader first emits the proposition, then allocates
  `CST(id,0)` for the selected declaration. [PjLink](meta/joint-step.goal)
  preserves the earlier proposition and identifies the new body.
  `PjOrigin` carries this pair through the loop to the archive row
  relation. [PjrArchive](meta/joint-requests.goal) combines those rows
  with an imported prefix. The log is nonempty, and each query has
  both a check at an earlier signature and a judgment at the final one.
  The joint log represents query triples, so equal triples can coincide.
  [JpProject](meta/joint-prefix.goal) constructs both section traces
  and aligns the parser history `N` with the joint declaration history
  `E`. [AjProject](meta/active-joint.goal) uses that alignment for the
  request loop. `JpCode` requires distinct identifiers for distinct
  active global spellings. This is a condition on the encoding of names,
  separate from the IDs returned by `graph::define`. The proof still
  needs fresh IDs, preservation of old rows and evidence that each
  `name(id).decl` selects the corresponding stored row.

These are one-way implications. They allow successful traces that
omit some refusal conditions, including resource limits and reserved
binder checks. The proofs assume the layout and decoder relations for
the represented data, including tag meanings, index constructors,
primitive dictionaries and numeric payloads. The imported name table,
pool and arity observations are parameters. Connecting those views
to a single initialized graph across calls is still required.

### From calls to typing

[KxRules](meta/elaboration.proof) extends the explicit-substitution
calculus with conversion of a typed subject, a rule discharging a
parameter over a closed domain, equations for sorts and the
[structural equations](meta/traversal.proof) for opening and closing.
The equations use full recursive traversal. `KxFromOpen` and
`KxFromClose` remove the implementation's metadata shortcuts before
using the equations. The rules are stated without inference, comparison
or check calls. `KxHas` and `KxEqual` quantify over all relations
satisfying those rules. This is an extension of `KHas` and `KEqual`.
Conservativity over the smaller calculus has not been established.

* [KxRefine](meta/refinement.goal) interprets all four kinds of completed
  call tree in any such pair of relations. [Applications and lets](meta/expressions.goal)
  convert the opened result to explicit substitution. [Binder proofs](meta/parameters.goal)
  transport bounded universe cuts through finite representatives and
  discharge the local at the same value in both the body and its type.
  The translation uses no set-model assumption.
* [KxSound, KxAgreement and KxConsistency](meta/elaboration.goal)
  separately check typing, conversion and consistency in the set model.
  The premise for a local variable holds for each member of the domain
  by splitting a fitting stack and using closed quotation. `KxCertificate`
  applies these results to the inferred proposition and checked term
  after establishing the prefix signature's validity.
* [KtWeaken](meta/archive-typing.goal) transports derivations to a larger
  signature. This allows the archive proof to retain both the prefix at
  a declaration and its typing in the final signature. `KtSeal` uses
  the actual sort path and conversion to universe zero.

## What is proved

Read the [calculus](meta/calculus.proof),
[machine](meta/machine.proof) and [required machine statements](meta/machine.goal)
together. A concrete example of an excluded conclusion is
`(KPi (KSort UvZero) KTop)`, the type `∀ P : Prop, P`. Any element of
its denotation would give an element of the empty set by application
to the empty proposition. This argument is checked in `KAbsurdEmpty`.

* `KHas` and `KEqual` are the least simultaneous closure of independent
  typing and conversion rules. A derivation works in every pair of
  relations closed under these rules. Terms and contexts are folds
  over constructors, with explicit weakening and substitution.
  [The model](meta/model.proof) builds a nested ordered-pair stack.
  `KCoreSound` gives membership for every environment satisfying the
  context, `KCoreEqual` gives equality of denotations, and
  `KCoreConsistent` excludes a closed proof of the type above.
  `KTypingSound` and `KConversionSound` allow a signature whose entries
  are valid in the empty context.
* [The first call model](meta/evaluator.proof) describes finite
  inference, weak-head and comparison trees. `MeRefinement` derives
  declarative typing and conversion by mutual induction. `MeSmall` and
  `MeArchive` compose this with each reflected checker return path.
  [Declaration chains](meta/environment.proof) preserve earlier
  lookups, admit an entry from a checked body and allow proof erasure
  only with a proof that the type is a proposition. [The initial
  signature](meta/signature.proof) proves the membership obligations
  for the semantic interpretations of the primitive operations.
* The second model includes the reflected application, let, product and
  lambda branches, with mutual calls between `infer`, `head`, positive
  `equal` and `check`.
  [The branch proofs](meta/branches.proof) use the actual output of
  opening on the specified row graphs. `MrTables` extends a valid table
  through an arbitrary finite sequence of transparent and sealed
  declarations. `MrSound` proves that the result of inference or checking
  denotes membership, and that positive equality and weak-head reduction
  preserve denotation, at every fitting stack. `MrNoFalse` excludes
  the closed falsehood above for all such traces. These results assume
  `MrReach` and derivations for the relevant calls. They leave production
  trace construction open. [The binder argument](meta/locals.goal)
  discharges a hypothetical fresh-local typing premise for each possible
  member of the domain. It assumes a closed domain row and recursive
  calls uniform in the local's value.
* [The initial tables](meta/bootstrap.goal) use the eleven parsed
  primitive types as terms, plus the natural numbers, successor,
  literals and both recursors. `MbSmallRun` needs no choice principle.
  `MbJointRun` adds the export rows and uses choice. [The arena
  model](meta/memory.goal) lifts reachable caches through extensions of
  the signature and proves that the body checks imply `MrRun`.
* [Identity](meta/witness.goal) gives a derivation for
  `λ (P : Prop) (p : P), p` for every signature. Each reflected guard
  accepts the constructed calls given a state and handles decoding to
  that term and type. `MbSmallPair` and `MbJointPair` construct application
  trees for `Prod Nat Nat`. These are abstract witnesses. In the
  opening graph a local with value `VNat` represents the argument.

## Foundations and representation premises

[The independent checker](meta.mkt), profile `makoto-hol/1`, implements
intuitionistic higher-order natural deduction with implication and
universal quantification over simple types, including predicates.
[Logic](meta/logic.proof) defines falsehood, conjunction, disjunction
and equivalence there. Theorems require proof terms. A constant of type
`Prop` is a proposition with no proof supplied. There is no dependent
type checker in this executable and no inference from a theorem name,
digest or success of an external command.

The following are hypotheses of the indicated results. The checker
does not assert that they have a model.

| Premise | Meaning |
| --- | --- |
| [VTheory](meta/sets.proof) | Extensionality, empty set, unordered pairs, unions, powersets, image and separation for ambient functions and predicates. Equality is Leibniz substitution. |
| [KHierarchy](meta/hierarchy.proof) | A family indexed by cuts, with level zero equal to Prop, membership at the next finite level, equality for equivalent cuts, inclusions and transitive universes closed under the stated operations at positive levels. Existence of this hierarchy is a substantive assumption. |
| [VInfinity](meta/naturals.proof) | A set containing the empty set and closed under von Neumann successor. The initial table also requires that set in the first type universe. |
| [VChoice](meta/quotient.proof) | An operation choosing a member of every inhabited set. Used by the combined signature. |
| [BiInj, BiSep, BiKeys](meta/binders.proof) | Injective successor distinct from zero and separation of row constructors and payloads. These are conditions on mathematical indices and trees. A bounded arena needs a separate correspondence proof. |
| [Level premises](meta/levels.goal) | Freeness of the index representation, order conditions, coverage of comparison regions and well-formed assignments as specified in each statement. |

`MsWord` is an abstract sort. For example, [PzIndices](meta/resolution.proof)
specifies the interpretation of every natural de Bruijn index by a
zero case and a successor equation. Interpreting that operation by
wrapping machine arithmetic would eventually repeat an index. A
concrete refinement must bound the indices used in successful executions
and show that each encoding agrees with the mathematical one on that
range. The proof makes no claim about the word size of the host.

[Function traces](meta/trace.proof) encode a section by the pairs
`(x,y)` with `x ∈ A` and `y ∈ f(x)`. Application takes a fiber. A
proposition is a subset of the singleton containing the empty set.
Every proof denotes the empty set, including a trace of a section
returning proofs. Beta requires domain membership. This matters for
relating arbitrary evaluation steps to the typing derivation.

### Why a successful head call alone is insufficient

[OdDomain](meta/offdomain.goal) proves that for a constant body
`Prop`, the beta equation in this model holds exactly when the
argument belongs to the domain. Compare the following two expressions.

* `(λ x : Type, Prop) Prop` has checked inference and reduction trees.
* `(λ x : (∀ P : Prop, P), Prop) Prop` has an empty function domain.
  The application denotes the empty set, while substitution gives the
  nonempty universe of propositions. `OdCounter` proves the inequality
  in every environment. This ill-typed example makes no claim about
  what the production checker accepts.

The `head` mode of [reflect.mkt](reflect.mkt) projects the two let
and beta paths, including the function, body and argument operands.
It skips unrelated branches. [MhSmallJoin and MhArchiveJoin](meta/head.goal)
combine a projected beta path with the earlier application inference.
The small path uses the argument's inferred type and positive comparison.
The archive path uses the argument check. Given valid recursive calls
and inclusion of the inferred product domain in the lambda domain, the
result preserves denotation and has the inferred type. The unchanged
archive rebuild is represented by reflexivity. Establishing this
domain inclusion for the actual head and inference calls, including
cached results and definitions unfolded on the way to the lambda,
is still open. These local lemmas do not assert that a complete
`MrRun` can already be extracted.

## What depends on source

* [frameread.mkt](frameread.mkt) translates the two marker scans
  separately. [BfExact and BfAgree](meta/framing.goal) establish
  exactly two ordered NUL positions and agreement between the scans.
  [lexread.mkt](lexread.mkt) projects comments, whitespace, words and
  token acceptance. The two sources must yield identical definitions.
  [The lexer proofs](meta/lexing.goal) bound the consumed positions,
  prove the restrictions on word bytes and recover the 160-byte limit.
  [spellread.mkt](spellread.mkt) reads the three declaration keywords
  and the two byte comparisons. [Spelling](meta/spelling.goal) uses a
  structural tree of bytes and proves both directions of comparison
  against that representation. No hash is used as name equality.
* [parseread.mkt](parseread.mkt) translates both readers' cursor
  changes and constructor operands. The normalized projections must
  agree. [BpCallBounds](meta/parse.goal) proves progress and bounds
  for every mode and depth. [requestread.mkt](requestread.mkt) recovers
  the command delimiters, lookup offsets, initial mode and depth.
  [stateread.mkt](stateread.mkt) checks the binder and arrow writes,
  active count updates, recursive depth and cursor restoration. Its
  two source projections must agree. The proofs use the emitted
  operands in the six [parser rules](meta/parser-state.proof).
* [declread.mkt](declread.mkt) and [jdeclread.mkt](jdeclread.mkt)
  project the declaration tags, delimiters, parse arguments, installed
  handles and name ranges. The compact reader stores the opaque handle
  for a theorem. The joint reader stores the index from the graph.
  [moderead.mkt](moderead.mkt) projects selected operations in
  `kernel.mkt::run`. [PyPlainExact and PyCertExact](meta/modes.goal)
  derive the absence of NULs in plain mode and exactly two ordered
  markers in certificate mode. The driver checks changes to the
  initial counts, segment advances, phase gate and exit tests.
  `PyRun` still describes two declaration loops followed by requests.
  The individual guard and cursor lemmas do not establish that every
  successful execution decomposes into those loops.
* [scoperead.mkt](scoperead.mkt) reads the three- and four-word name
  layouts. [Scope](meta/scope.goal) and [resolution](meta/resolution.goal)
  cover newest-first lookup, de Bruijn indices, anonymous domains and
  restoring the active prefix after nested writes. [atomread.mkt](atomread.mkt)
  projects keyword, built-in and sort tables. [digitsread.mkt](digitsread.mkt)
  supplies the decimal guards and operations. [Numeral proofs](meta/numerals.goal)
  establish the nine-digit limit, leading-zero check and agreement
  between the input scan and the copy in the graph byte pool.
* [noderead.mkt](noderead.mkt) recovers tag selection and graph fields.
  [Constructor proofs](meta/construct.goal) cover compact arena reuse,
  fresh rows and graph appends. [The reader instantiations](meta/instantiation.goal)
  lift those results to the full recursive parse, including literal
  values in compact rows and offset-length pairs in the graph.
* [pathread.mkt](pathread.mkt) translates selected operations in
  `external`, `emit` and `imported`. [PhSound](meta/imports.goal)
  allows an arbitrary initial bucket. A hit must match a nonempty
  string component byte for byte under the indicated parent. The
  stored link is followed on a miss. [PuSound](meta/path-levels.goal)
  handles the optional colon, comma separators, digits 0 through 3,
  the 31-argument bound and final sort handles at the supplied offset.
  [PeOk](meta/external.goal) joins the dotted path, nonzero declaration
  ID, matching observed arity and four graph fields to the decoded leaf.
  The retained identifier and level vector still require a correspondence proof to
  the imported declaration and its universe substitution.
* [archiveread.mkt](archiveread.mkt) reads the archive declaration
  loop, block loop, tag dispatch, level-zero test and check operands.
  [MaCoverage and MaFamilies](meta/archive.goal) account for the indices
  from one to the respective exclusive bounds. `MaAdvance` represents
  the history update on the decoded tag. Its link to the graph storage
  remains open. [graphread.mkt](graphread.mkt) reads the fields and tags
  selected by `graph::define`. `MaDefined` connects those writes to the
  declaration check for a given row. `MaCompose` joins a verified
  imported prefix to the three translated sections. `MaJoint` obtains
  validity of the imported table from the archive proof.
* [reflect.mkt](reflect.mkt) reads each `check` body, including the
  two different argument orders for equality. It also locates the APP,
  LET, PI and LAM arms in `synth` and `infer`. It emits [definitions](meta/guards.proof)
  in [stateful return semantics](meta/flow.proof) and [projected call
  semantics](meta/paths.proof). The latter assume the handles have
  been decoded and omit allocations and failing paths. Replay uses the
  fresh output. Tests change operands and guards and bypass the copy
  comparison to require a proof failure.
* The same reader checks the layouts and selected guards in
  `add_name`, `lookup`, `declaration` and `run`. [Reverse scans](meta/scan.goal)
  recover a row on a hit and prove absence on a miss. They establish
  uniqueness at a global name and trace a selected row to a theorem
  insertion. A definition that aliases a sealed value cannot be
  requested by its alias. [The certificate loop](meta/phases.goal)
  excludes checks in the first two sections and new declarations in
  the last. Its request log is nonempty and covers exactly the ordinals
  below the count. Each ordinal determines all fields. Repeating a row
  at a new ordinal preserves both occurrences in this model, which
  omits resource limits and allows fresh call states per request.
* [telescopes.mkt](telescopes.mkt) translates the eleven literal
  primitive types in [kernel.mkt](kernel.mkt). [TsSub, TsBinary and
  TsIrrel](meta/telescopes.goal) check membership at the translated
  types. The `syntax` mode translates the same trees to `KPi`, `KApp`,
  `KSort`, literal symbols and de Bruijn indices. The `proof` mode
  proposes derivations that [both translations agree](meta/telescopes-kt.goal)
  at every stack, using projection lemmas for the bound indices.
  The independent checker replays each proof against both definitions.
  [recursor.mkt](recursor.mkt) translates the node construction
  in `rec_type` into a term with explicit indices. [RcShape and
  RcExact](meta/recursor.goal) check syntax and meaning, including the
  step hypothesis and the final motive application.
* [Quotation](meta/quotation.goal) connects [binder traversal](meta/binders.goal)
  to semantic substitution and abstraction. [Level graphs](meta/levelgraph.goal)
  connect symbolic comparison and instantiation to level values.
  The quotation dictionary can contain literals and sort atoms with
  their original universe cuts. These graphs are manual formalizations.
* [rows.mkt](rows.mkt) extracts the key comparisons and stored fields
  from both interners. [The row proofs](meta/rows.goal) check hits
  through arbitrary collision chains, projection of fresh keys, initial
  links and clearing of the memo fields. They use aligned, nonwrapping
  addresses, faithful projections, older children and valid links.
  [Cache proofs](meta/cache.goal) require an immutable row prefix,
  decoding equations, a valid reset and justification of each new hit
  from the prior state. [The comparison proofs](meta/comparison.goal)
  connect the archive's equality flags and both paths through interning
  to positive comparison. Pending comparisons carry no successful result.
  [Application spines](meta/spine.goal) require justification for the
  heads, skipped arguments and successful child comparisons.
* [jointread.mkt](jointread.mkt) extracts the translator's declaration
  gates, operand order, sealing and counting rules. [reductions.mkt](reductions.mkt)
  projects the six pair and subtype rewrites, successor and recursion.
  [The equations](meta/reductions.goal) assume the specified typed
  operands and head calls. [evaluate.mkt](evaluate.mkt) projects the
  archive integer fast paths. [Their bounds and dispatch](meta/evaluate.goal)
  require qualified operations, word and division semantics, and
  successful operand evaluation.
* Separate derivations cover [pairs and subsets](meta/pairs.goal),
  [natural recursion](meta/naturals.goal), [quotient operations and
  axiom signatures](meta/quotient.goal), [indexed data](meta/inductive.goal)
  and [propositional families](meta/propositional.goal). The last two
  use abstract labels, slots, index assignments and explicit size or
  recovery conditions. [Arithmetic](meta/arithmetic.goal) derives the
  mathematical operations from the open qualification equations and
  states the hypotheses needed to bound intermediate values.

## Open implementation obligations

1. Construct `PoRun`, `PyRun` and `JpGraph` from successful executions.
   Account for `main`, command-line selection, input buffering and the
   control flow that chooses each trace constructor. Connect actual
   three- and four-word arrays to the functional table updates and
   lookup folds. Derive the decoder equations, word bounds, initialized
   arena, fresh identifiers and concrete cache updates and resets.
   In particular, relate the graph name pool, imported universe tables
   and declaration indices to the joint reader, and show how the
   [joint translator](joint.mkt) and archive loop describe the same
   rows in the same order.
2. Construct a finite derivation from every successful [small](kernel.mkt)
   and [archive](terms.mkt) call. Account for all return paths, including
   reductions on well-typed arguments, fresh-local comparison, binder
   handling, proof irrelevance, projections, literal operations, matching
   universe arguments and all conversion shortcuts.
3. Connect the actual inductive block validations to the indexed family
   hypotheses, prove the concrete recursor and projection equations and
   show that the accepted boundary declarations denote the operations
   used in the model. Include mutual blocks, nested families and
   elimination from Prop.
4. Compose these results through the three public acceptance paths.
   The final premise must describe a successful run of each executable
   on the supplied input, without a separate successful-derivation
   hypothesis.

The trusted base of the current replay includes the small HOL reader,
its type checking and beta conversion, the mathematical encodings and
goal selection, source translators and their interpretation of Makoto,
driver, bootstrap, generated runtime, system C compiler and host.
The production kernels remain trusted for production replay.

## Proof format

A file contains declarations, then one NUL byte, then one or more
`(check name proposition)` forms. A check names a proved theorem and
requires the given proposition up to definitional equality. The
declaration forms are `sort`, `type`, `const`, `def` and `thm`.
`(-> A B C)` associates to the right. It denotes a simple arrow on
types and implication on propositions. `Pi` binds object variables.
`fn` introduces functions, universals or implication proofs according
to the sorts of its binders and body. `let` names a checked expression.
Object binders use de Bruijn indices. Proof assumptions never become
objects. Definitions unfold and applications reduce by capture-avoiding
beta substitution. The limits on input, interned nodes, nesting and
work only allow refusal. There is no acceptance on timeout.
