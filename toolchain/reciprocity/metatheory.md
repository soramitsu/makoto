# Soundness of native dependent replay

**The implementation proof is open.** For the modeled small certificate
loop, archive and joint paths, the independent checker now derives typing
judgments and proves their semantic validity under the stated assumptions.
The missing implication is from successful production execution on the
original bytes to those models. In particular, a term's byte range does
not determine how its arena handle decodes.

## Replay

From the repository root, with the system C11 compiler available, run

```sh
PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh metatheory
SANITIZE=1 PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh metatheory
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
each checked 1,305 theorems and 484 required conclusions. The suite
rejected 176 invalid inputs, including changed source operands, altered
mathematical rules, malformed frames and invalid proof terms. The number
of theorems gives no measure of production path coverage.

Both runs used frozen source copies, Apple Clang 21.0.0 on ARM64 and
the same Makoto seed built from the pinned C11 snapshot. Its decompressed
source SHA-256 was
`fa4615810013fe8c64c34a7f086516379d615c5bc3535dd7cb5789194edc630f`.
The driver checks the snapshot when there is no existing seed executable.
The digest identifies the bootstrap input. The HOL checker still reads
and verifies every derivation.

The separate [dependent tests](../../examples/learn-reciprocity/kernel-test.sh)
accepted the closed identity twice in one request section and rejected
68 invalid certificates. These include a false first or last request,
a query in either earlier section and naming a definition as a theorem.

## Where to start reviewing

| Path | Main checked conclusion | Input still required |
| --- | --- | --- |
| Small certificate | [KxSelected and KxCertificate](meta/refinement.goal) locate the name and type in the request section and derive typing and membership for every logged request. [MtCertificate](meta/certificates.goal) traces its handle to a checked theorem. | [BdRun](meta/sections.proof) on an indexed byte stream, including a parse return relation, lookup, projected sort and body calls and history updates. |
| Archive | [KtBodies](meta/archive-typing.goal) types every ordinary and theorem body. [MaSound](meta/archive.goal) derives validity of the final table and excludes a closed derivation of falsehood. | `MaLoop` for typing. Semantic validity also requires initialization, boundary and family checks, and proofs that these checks justify the extra rows in the starting signature. |
| Joint | [KtAccepted and KtRequested](meta/archive-typing.goal) derive typing for the imported bodies, requested constants, propositions and sealed proofs. [MaJoint](meta/archive.goal) derives semantic validity and excludes an absurd request. | `MaAccepted` with the archive premises above and `MaSuffix` for the three translated sections. The latter includes name probes, graph writes, calls on those rows and a map from identifiers to terms. |

These statements quantify over successful traces. The independent
checker does not execute the production kernels. For example,
[BdNonempty](meta/sections.goal) proves that the trace log includes
ordinal zero and that the ordinals below the final count select unique
rows. It still takes a trace. A proof that the executable constructs
such a log must also account for the actual storage behind each row.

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
* [parseread.mkt](parseread.mkt) projects the small reader's recursive
  cursor changes. [BpCallBounds](meta/parse.goal) proves strict progress
  and the upper bound at all modes and depths. This includes restoring
  lookahead and scanning a nonempty sequence of arguments. The projection
  allows any of the supported keyword tags in the keyword branch and
  omits built-in rejection, allocation and term construction.
  [The cursor induction](meta/cursors.goal) tracks a lower bound and
  converts the post-call counter comparisons to phase permissions.
  [BdCertificate](meta/sections.goal) combines the three sections.
  `BdLocated` exposes the `check` token, name, type parse interval,
  returned handle and closing parenthesis within the final section.
  The return relation `R` is an input to this theorem.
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

1. Derive the successful reader traces from the input and program
   states. Prove that the cursor projection and the handle returned by
   `parse` describe the same syntax, including mode selection by spelling,
   binder scope, shadowing and restoration of the active name prefix.
   Connect the packed lookup rows and their byte comparisons to
   `MnScan`. Include the plain small-kernel mode, imported syntax,
   universe tables and [joint translator](joint.mkt). Prove counter
   bounds, continuity of states, graph and arena initialization,
   storage projections, freshness, cache updates and resets. In
   particular, show how the appended joint graph and the subsequent
   archive loop describe the very same rows in the same order.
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
