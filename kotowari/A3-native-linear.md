# Appendix A3 — Makoto linear integer evidence

Normative for replay profile **`makoto-linear/3`**. This profile verifies an
obligation by ruling out every arithmetic case in which the claim could be false.
Kamotsu embeds the Makoto checker and runs it through the reference interpreter.

## 1. Profile selection and base

New packages created by `kamotsu new` declare `proof_profile = "makoto-linear/3"`
in their manifest's `[toolchain]` section. The compiler tries the native profile
first for ordinary checking, emission, builds and execution. A package that selects
the Lean profile can fall back to that checker if the native profile cannot verify
the linked program. Explicit `prove` and `build --release` use the selected profile.
The `--native-proofs` or `--lean-proofs` flag selects a profile for production.
Without a flag, the producer uses a recognized profile from the package lock,
then the optional root manifest profile, then the embedded `makoto-linear/3` default.
Each release uses one profile for every goal. Verification selects the locally
implemented profile named by the Ofuda's `toolchain.saniwa_profile` and
compares the entire regenerated toolchain identity. [Profile selection](05-toolchain.md#2-commands) · [Lean proof-term replay](A2-evidence.md)

Existing manifests and locks naming `makoto-linear/1` or `makoto-linear/2`
continue to select native proof production. An unlocked build writes fresh
version 3 evidence. Reproducing an earlier locked release or replaying its
Ofuda requires the compiler it names. Version 2 introduced the `cuts` and
`steps` fields. Version 3 gives preservation of a verified prefix across a
single store its own `pointwise_store` selector.
The verifier checks the exact profile and kernel build before accepting evidence.

The kernel name is `makoto-linear`, its version is `3`, and its build digest is
the Makoto toolchain build digest. That inventory includes the checker source
and its implementation dependencies. The proof library digest is
`digest(proof-library, "[]")` over the two ASCII bytes. The stock producer
records portfolio `linear-elimination/3`. The base digest uses the A1 §9
construction with this kernel build, an empty support list, Ukehi's prelude and
definitions digests, and every regenerated obligation ID and goal digest in order.

Before admitting a base, Kamotsu MUST inspect every recursive specification
function in the linked program, including unused declarations. Admission uses
bounded schemas. The **guarded sum** has one `Seq<u64>` parameter, mathematical integer result,
no explicit precondition and the single measure `len(s)`. For a nonempty
sequence let `last = len(s) − 1`. Its body returns zero on an empty sequence,
and otherwise calls itself on `subrange(s, 0, last)` and adds `int(s[last])`.
The verifier matches the exact validated Core tree, the declaration ID of the
self-call, and the complete Ukehi-emitted definition. It checks the generated
guard on **every** in-range element (`0 ≤ s[i] ≤ 2⁶⁴−1`), zero result outside
the guard, and emitted measure `(len(s) + 1).toNat`. [Recursive schema recognition](../crates/ukehi/src/sum.rs)

This schema is total. On nonempty lists the prefix has one fewer element and
inherits the element bounds. Induction on length identifies the result on the
guarded domain with the mathematical sum of the elements. This justifies the
sum and update rules in §3. The verifier still regenerates and checks the
package's obligations, including those concerning recursive calls.

The **integer countdown** has a single source measure that is a mathematical
integer parameter `m` and an emitted measure exactly `(m + 1).toNat`.
Every direct self-call must pass `m − c` at the same argument position, for
a positive integer literal `c`. At each such call the verifier must establish
`m ≥ 0` using the declaration's precondition or guards on that path. It
recognizes sufficient comparisons against literals under branch polarity,
negation and positive conjunction. For example, in the false branch of
`m < 0` the current `m` is nonnegative. The next natural measure
`max(0, m − c + 1)` is then strictly smaller than `m + 1`, including when
the subtraction steps past zero.

The verifier traverses the original Core preconditions and body and independently
checks the complete Ukehi-generated declaration, including the guard and
default. Direct self-calls must be applied at the original arity, must occur at
least once and must have the same count in both representations. Recursive
calls in a precondition, an unsupported source binding form, or failure to
justify even one call prevents countdown admission. Each traversal permits
32,768 visits and depth 128. Countdown admission establishes totality only.
The checker also admits interval measures with strict endpoint progress under the
actual path predicates, scoped subtraction aliases, positive integer quotients
with strict decrease, and strict list prefixes on nonempty inputs. Every
recursive declaration in the regenerated base must pass both the Core and
emitted-term checks. [Recursive admission](../crates/ukehi/src/countdown.rs)

The **linked countdown** in 0.2 admits a fold over a refined record with one
owned link. Its second argument is an `Option<Box<R>>`. The first argument
and result have the same mathematical integer or map type. The empty arm
returns the first argument. The reached arm makes exactly one self-call,
passing the matched node's link. The new accumulator may use the incoming
accumulator, fields of this node and other checked specification functions.
The fold and its rank helper have no explicit preconditions.

The nonrecursive helper returns zero for an empty history and the reached
node's `u64` depth plus one in mathematical integers otherwise. The record
invariant compares the same field on the child and parent using strict
inequality. For an empty child, zero is less than the parent's depth plus
one. For a present child, adding one to both depths preserves strict order.
In both cases the current measure is nonnegative, so the single-component
natural embedding preserves the decrease.

[Admission](../crates/ukehi/src/countdown/linked.rs) checks the source field
indices and the generated projections, binders, guard, helper, call and
termination component. The nonnegative bound must be a positive conjunct
under the reached option's own equality. Neither the domain nor the default
may call a specification function. An additional self-call, a mismatched
binder or an exhausted traversal prevents admission. This rule establishes
termination only. Result refinements, preservation of the recursive domain
and the ordinary source decrease still require their own proofs. No new
witness form or interpretation of existing arithmetic weights is introduced.

The verifier can unfold eligible nonrecursive functions over the generated
carriers using Ukehi's own terms and declaration table. Up to 32 parameters are
admitted by the bounded symbolic expansion. Eligible bodies include options,
records, fieldless enums, projections, typed literals and pattern matches.
Each use freshens the binding identities of universals, existentials and
`some` patterns. A local `let` substitutes its value in the body after
interpreting that value in the enclosing scope. The relational translation
can expand only the outer application in the claim, keeping nested calls
available for congruence. The pinned syntax
checker limits a body to 128 nodes and depth 32. Expansion permits 12 nested
calls, term depth 256 and 65,536 node visits per goal. [Definition unfolding](../crates/ukehi/src/unfold.rs)

## 2. Evidence object

An object MUST be in Makoto canonical JSON, fit in 1,048,576 bytes, and contain
the following members. The optional component array appears only in a composite derivation. The evidence digest and bundle filenames follow
the usual Ofuda rules.

| Member | Required value |
| --- | --- |
| `profile` | `makoto-linear/3` for Ukehi rules 1. For rules 2, use `makoto-linear/4` or an exact prepared certificate identity specified in §5. |
| `prepared` | Only `true` is encoded. It selects regeneration of the §5 preparation named by the certificate profile. Specialized identities require this field. Omission selects the original goal for a base profile. |
| `base` | The verifier's regenerated base digest |
| `id` | The externally selected obligation ID |
| `goal` | Its regenerated goal digest |
| `translation` | The selected derivation in §3 |
| `cuts` | For `pruned`, the strictly increasing split positions at which the verifier must emit prefix rows. Omitted for ordinary derivations. |
| `components` | For a composite derivation, one noncomposite translation per regenerated leaf, in order. Omitted for every other derivation. |
| `steps` | For a tree derivation, the ordered inference rules and the selected translation for every leaf. |
| `weights` | One array per regenerated branch, in order, and one integer per row in that branch, in order |

Each weight ranges from 0 through 9,223,372,036,854,775,807 inclusive. This is
the nonnegative part of the signed 64-bit canonical JSON integer range.
The verifier MUST compare the envelope with its own inputs, require canonical
bytes and check both array dimensions against the regenerated matrices.

## 3. Generating counterexample branches

Every translation starts from the same verifier-selected goal. The producer tries supported translations. Replay runs exactly the one named in
the evidence and regenerates its branches.

| Translation | Operations in order |
| --- | --- |
| `direct` | Lower the original goal to arithmetic branches. |
| `expanded` | Unfold eligible definitions, introduce leading universals and implications, normalize Euclidean division and XOR, then lower. |
| `contextual` | Unfold eligible definitions, then perform steps 1–4 below. |
| `focused` | Perform the contextual steps with additional premise selection for large contexts and context simplification immediately before the first universal instantiation. This exposes indices found by substituting earlier assignments into reads. |
| `case_components` | Propagate unconditional constructor equalities, specialize on an observed constructor or guard, and discharge each regenerated conjunct and universal introduction in every case. |
| `word_cases` | Interpret an exact low mask as Euclidean remainder. Dropping a positive remainder on its identity interval requires both inclusive lower and exclusive upper bounds. If the bounds are undecided, replay the complementary case as well. |
| `integer_relations` | Use guarded Euclidean quotient identities and close integer difference constraints on observed equality classes. Edge costs add along paths, and a negative cycle is inconsistent. |
| `grounded`, `predicate_facts` | Evaluate actual declaration bodies under unconditional concrete equalities. A partially observed list supplies its known length and cells. Reconstruction needs every index inside that length. Positive predicate facts can contribute observations through their checked guards. |
| `concrete_encodings` | Establish an option constructor from its discriminator or a positive match with an impossible alternative. Reuse observations on its arbitrary payload. To recover an encoded value and endpoint, verify the proposed value against the complete admitted encoding on the same inputs, then apply codec uniqueness. |
| `sliced` | Keep the connected component of premises sharing variables with the claim, then expose predicate definitions and evaluate concrete observations in that component. |
| `integer_cuts`, `focused_cuts` | Add integer inequalities obtained by adding rows with nonnegative weights and dividing by a positive common divisor of all variable coefficients, rounding the constant down. |
| `arithmetic_classes` | Propagate equalities and Boolean gates in the counterexample. Generate linear identities and signed Euclidean quotient bounds over the resulting integer classes. Refute each branch, including both strict orders of a selected disequality. |
| `affine_classes` | Collect opposite inequality rows as integer equations. Reduce by unit pivots and propagate equality of identical affine forms through function applications, then refute every counterexample branch. All coefficient arithmetic is checked. |
| `lifted_products` | Only under `makoto-linear/4-big-integers/1` (§5). Name every observed integer expression and every monomial of degree two or three over those names, lower, then add products and squares of the rows of each branch. |
| `affine` | Normalize integer offsets and literal multiples inside observed arguments before applying equality and order congruence. |
| `finite_range` | Enumerate the integers from zero up to an observed small boundary of a word operation. Replay every individual case and both unbounded tails. |
| `control` | Propagate Boolean guard assignments before splitting an observed constructor, then replay the resulting guarded obligations. |
| `tree` | Replay the selected introductions, constructor cases, existential witnesses and declaration rewrites in preorder. Rebuild the exact branches locally and require every leaf and every arithmetic witness. |
| `inverted_cases` | Refute the negated conclusion by opening positive existential premises, expanding observed contracts and eliminating conditional return values excluded by the actual comparison. Check every case of the finite controls chosen from those contracts. |
| `contract_cases` | Recover an option from a false presence test and split the option that selects a joined return. Invert each contract and specialize negated existence at in-scope witnesses, retaining the original range and all guards. |
| `discrete_cases` | Check that the observed integer predicate is exactly a disjunction of literal equalities. Replay one case for each value and the complement in which the predicate is false. |
| `discrete_ranges` | After an exhaustive width split, expand checked predicate declarations, prove every positive conjunct and introduce each universal range index in its original scope. Instantiate positive universal premises at that same arbitrary index with their range guards intact. |
| `bounded_words` | Bound observed integer declarations on context-specific input intervals, expand packed unsigned word identities under their guards, and refute the resulting arithmetic branches. |
| `function_bounds` | Evaluate admitted integer functions on inclusive input intervals. Each undecided conditional includes both return paths. The result interval is conditional on all input bounds. |
| `computed` | Evaluate closed expressions and conditional specification definitions with their actual bodies, domain checks, defaults and scoped environments. Retain any expression for which evaluation reaches its work limit. Continue with focused translation. |
| `bounds` | Derive interval bounds from positive conjuncts and the prelude definitions. A missing bound or arithmetic overflow gives no corresponding finite endpoint. |
| `congruence` | Apply equality congruence, constructor discrimination, conditional reduction and propositional case analysis to the asserted premises and negated conclusion. Bound syntax stays opaque. |
| `pointwise_store` | Extend a proved prefix by one element. Check the store position against the previous prefix end, the upper bound against the destination length, and the stored value against the specified result at that index. Compare the old and new pointwise expressions at the same symbolic index. |
| `sparse`, `thin` | Select up to fourteen or four relevant premises after context simplification, then apply focused translation. |
| `relational` | Expose the head predicate of the claim and preserve repeated typed applications while simplifying record or option observations. |
| `polynomial` | Normalize bounded integer polynomials. Treat the observed monomials as independent integer columns and add products of pairs of nonnegative rows whose monomials are already represented. Arithmetic replay must refute each resulting branch. |
| `recursive` | Regenerate a bounded set of one-step equations at observed admitted recursive calls. Retain every domain and branch guard. |
| `abstract` | Preserve connectives while abstracting unsupported propositions and observed data. Interpret each fresh proposition by its original truth value and each integer atom by its original value. Retain the original guards on instantiations. |
| `pruned` | At the selected split positions in the abstract arithmetic problem, emit the current conjunction as an obligation. Each prefix covers every continuation and requires a contradiction witness. Independent replay performs no search for split positions. |
| `cases` | Regenerate all constructor branches of a selected outer datatype, both truth values of a condition, or every alternative of a positive disjunction. A `some` payload is an arbitrary fresh value of the exact carrier. |
| `call_footprint` | Transport a pure application across equal observed reads. Reconstruct every finite index or the entire recursive read interval, with the original predicate’s length, scalar arguments and full element domains. |
| `checked_call_value` | Reuse the value of a pure call from a positive equality after checking its scalar arguments, list domains and every read in its regenerated footprint. |
| `frame_return` | Decompose a constructor return into its full set of obligations, including both arms when an earlier option controls the result. Check read-footprint equalities and all complete integer partitions used to establish scalar flags. |
| `copy_step` | Split a read after a point write at indices with a shared additive offset. In the equality case check the write is in bounds and its source cell is correct. In the disequality case require the earlier copied range. |
| `rejected_cell` | Under a negated predicate or established `none` return arm, specialize a universal equality from the assumed predicate at a positively observed unequal cell. Prove every original index guard. |
| `guarded_calculation` | Select a guarded branch of a regenerated integer recurrence, expand its actual pure helpers, and compare the resulting update with the executable expression using prior positive equations. |
| `packed_word` | Reassemble one, two, four or eight bytes using the complete regenerated unsigned bitwise recurrence, its actual domain at every count, and the established value of every contributing byte. |
| `frame_observations` | Specialize positive cell equalities at observed indices, follow guarded reads through point writes, and verify all path conditions and the rewritten claim. |
| `read_chain` | Compose guarded equalities at a single read index through up to eight links. Regenerate each quantified range condition and require the arithmetic evidence to establish every guard, including index disequalities for point updates. |
| `frames` | Specialize positive frame premises at matching observations and retain their range guards. Check the resulting read and arithmetic obligations. |
| `components` | Split conjunctions after right introduction. Check both branches of propositional conditionals under complementary premises. Every resulting leaf must replay. |
| `induction` | Generate the return-path obligations for a result property of an admitted definition with fresh parameters. Each smaller self-call's property is guarded by its own domain. Require every step and the original caller strengthened by the conditional property to replay. |

**Concrete integer buffers.** The closed evaluator can represent a
`List.replicate` of at least 4,096 integers with up to 64 distinct cells
that differ from its fill. Each change costs three nodes in the value
budget. A write of the fill removes the entry. Rewriting an existing
entry uses no additional slot. An out-of-range write leaves the sequence
unchanged and an out-of-range read returns zero. A clipped subrange
rebases the retained indices. A short slice returns to ordinary list
storage, which allows at most 4,095 scalar elements. A long slice without
changes returns to a replicate.

The 4,096-node limit also applies when the contextual evaluator rebuilds
a value from known parts. The deferred call cache charges once for cells
shared by successive integer-list arguments with the same immutable
allocation. Each argument still costs a node. Equal lists stored in
different allocations pay separately. Sharing never increases the
per-value limit.

The fill occurs at a strict majority of indices. Equal long sequences
therefore have identical lengths, fills and changed cells. Reduction
prints the ordinary `Makoto.Seq.update` operations in ascending index
order over the replicate. The certificate format and the meaning of
these terms are unchanged. A 65th distinct non-fill cell stops this
evaluation. Other derivations must still establish the original goal.

For a universal element range, the evaluator checks the fill and every
changed value. The subject must be a known variable or field path
independent of the quantified index. The upper bound must be the same
subject's length or an integer literal equal to its actual length.
Other bounds go through the ordinary bounded quantifier evaluator.
[Implementation](../crates/ukehi/src/ground/sparse.rs) ·
[Sequence laws](../formal/lean/audit/NativeProof/SparseValues.lean)

The contextual and focused steps continue below. Record projections, finite
enum cases, options and integer-list equality can introduce fresh
observations. A possible original counterexample must extend to the generated
observations. An equal-length pair of distinct integer lists has a differing
in-range index. Every rule that uses this fact preserves the index and range
constraint. [Typed declaration information](../crates/ukehi/src/datatype.rs)
· [Records and options](../crates/kamotsu/src/native_proof/records.rs)
· [Sequence comparison](../crates/kamotsu/src/native_proof/list_equality.rs)

1. Substitute literal integer lists established by whole equalities into a
   leading universal claim. Evaluate closed expressions and introduce leading
   universal quantifiers and implications.
2. Instantiate universal premises, simplify the context, simplify integer
   options, simplify the resulting context again, then evaluate closed
   expressions. Introduce any newly exposed leading universals and
   implications. If the claim began this second introduction with a universal,
   instantiate premises again using the new arbitrary indices.
3. Normalize Euclidean division, then apply implications whose exact
   antecedents occur among the known hypotheses. Normalize guarded sums,
   sequence prefixes, integer-list equality, sequence reads and packed words, in that order.
4. Normalize signed truncating division and remainder, integer conditionals,
   Euclidean division and fixed-width XOR, in that order. Lower to the
   arithmetic branches in the pinned order. [Replay pipeline](../crates/kamotsu/src/native_proof/mod.rs)

**Large contexts.** The focused translation selects whole hypotheses before
unfolding, after its extra context simplification, before its second right
introduction, and after XOR normalization before lowering. At each point,
a context of at most 128 hypotheses passes through. For larger contexts,
the pass accepts up to 4,096 binders and 4,096 hypotheses. It retains the
claim, every binder, and up to 40 original hypotheses in their original order.
Every valuation satisfying the original premises satisfies the selected subset,
so a refutation of the weakened context still establishes the original claim.

Candidate selection starts with outer binding identities appearing in the
claim. In groups of up to eight, it selects whole facts by overlap with these
bindings and those introduced by earlier selections. A premise equal to the
claim or to false has priority, followed by assignments to a relevant binder,
greater overlap, fewer distinct dependencies and later position. Eligibility
uses a budget of 512 nodes per term and 131,072 visits per pass. An uninspected
premise can be omitted. Source labels and proof scripts play no role.
[Premise selection](../crates/kamotsu/src/native_proof/premises.rs)

The verifier translates the hypotheses together with the negated claim. It
expands their Boolean structure into branches of simultaneous inequalities.
Each row `[c, a₁, …, aₙ]` means `c + Σ aᵢxᵢ ≥ 0` over mathematical integers.
In particular the negation of `r ≥ 0` becomes `−1 − r ≥ 0`. Lowering uses checked
signed 128-bit arithmetic for coefficients. Boolean and propositional variables
can take either truth value. Scoped variable identities distinguish binders.
For a nonconstant row, let `g` be the greatest common divisor of the absolute
variable coefficients. When `g > 1`, the verifier divides each variable
coefficient by `g` and rounds the constant down to `floor(c/g)`. This preserves
the inequality for every integer assignment.

Affine sums, differences, constant multiples, comparisons and their supported
logical combinations can be lowered. An unsupported premise is dropped
in its entirety. This enlarges the possible counterexample set, so a refutation
still rules out a counterexample to the original goal. The claim must translate
in full. A resource limit or coefficient overflow makes that translation
unavailable. The obligation stays open if no translation produces accepted
evidence. If propositional simplification rules out all branches, the verifier
emits one constant contradiction row with constant −1 and zero coefficients.
It folds Boolean constants and identical or complementary tests, then
propagates truth assignments in both directions through the shared graph
of negations, conjunctions, disjunctions and equivalences. An inconsistent
assignment removes the case. At a fixed point the verifier can partition
the remaining cases by both truth values of an unresolved input. The
expansion budget allows 65,536 gate evaluations.
If two rows already collected in one branch have opposite variable coefficients
and a strictly negative sum of constants, the verifier can finish that branch
early. The resulting prefix still requires an independently checked witness.
Other branches continue to expand.
The retained columns follow original binder order. The pinned lowering
implementation supplies branch and row order. [Goal lowering](../crates/kamotsu/src/native_proof/lower.rs)

**Closed evaluation.** The contextual translation first evaluates supported
scalar expressions, including literal-list lengths and reads. A false left
operand decides conjunction and implication, and a true left operand decides
disjunction, including when the right operand remains symbolic. For a universal
over integers with explicit bounds `lo ≤ i < hi`, it can evaluate the predicate
at every index of a concrete half-open range of up to 256 elements. An empty
range satisfies the universal. A symbolic bound or an unknown evaluation
leaves the expression available to later rules. The evaluator permits 131,072
visits and depth 192. [Closed evaluation](../crates/kamotsu/src/native_proof/closed.rs)

**Right introduction.** The verifier opens up to 128 leading universal
quantifiers and implications on the right of the goal.
Each universal introduces an arbitrary variable with its scoped binder identity.
Each implication adds its antecedent as a hypothesis. Earlier hypotheses retain
their original scope, and the enlarged context must fit the binder and hypothesis
limits below. [Quantifier introduction](../crates/kamotsu/src/native_proof/quantifiers.rs)

**One identity for each variable in scope.** The rules look a variable up by
identity and do not track which binder is nearest. No binder in a goal may repeat
the identity of a goal variable or of a binder around it. The checker tests this
for the regenerated goal, for a prepared goal, for each subgoal and at the start
of each translation, and refuses a goal that fails. Copies of one quantifier in
separate places may share an identity. When right introduction opens one of
them, the copies in the premises get new identities.
[Scopes](../crates/ukehi/src/scope.rs)

When a predicate body is both the claim and the right side of a retained
definition equivalence, its two quantifiers have independent scopes. If opening
the claim causes a binder collision during option or datatype normalization,
the recursive translation can retry once with fresh local identities in the
claim. The copy must preserve every free variable and pass a structural
alpha-equivalence check. The original equation, its scope and any previously
successful translation remain unchanged.
[Scoped predicate copies](../crates/ukehi/src/equations.rs)

**Universal instantiation.** In the contextual translation, a whole positive
integer universal premise can supply an instance of its entire binder-free
body, including any range guard. Candidates are integer literals or outer
integer variables in the current claim. Variables and literals at read and
update indices take priority. Ordinary candidates are used when no index
candidate occurs. For a frame claim ending in equality between two reads, the
verifier selects universal premises with that same conclusion shape when any
are available. A two-index ordered-read premise can also be specialized.
For example, a claim `s[i] < target` and another observed read `s[mid]` can use
the instance relating `s[i]` to `s[mid]`. A lower bound can use the opposite
order. The second index comes from a positive equality, disequality or
comparison on the same integer-list binder, possibly within a conjunction.
Substitution uses binding identities, keeps every guard on both indices,
and leaves each antecedent before the inner universal in its original scope.
Each pass considers up to eight candidates per collection and adds at most 16
instances, subject to 128 total hypotheses, 4,096 traversal visits and depth 128. [Universal instantiation](../crates/kamotsu/src/native_proof/instantiate.rs)

**Context simplification.** Split conjunctions in a whole positive premise
into their conjuncts. An unconditional equality with an outer variable on the
left can rewrite subsequent premises and the claim using its binder-free right
side. Reflexive equality and equivalence simplify to true, and reflexive
disequality to false. Substitutions stay within their scope. A copied expression
has at most 32 nodes. The pass permits 32,768 units for visiting and copying,
with traversal depth 128. The length of a `List.replicate` with a natural
literal count is that count. Supported pushes, constant-position reads and equality
of literal integer lists can simplify directly. Element-by-element equality
expansion accepts up to 64 elements. An integer universal can receive an outer
substitution when its fresh binder cannot capture the replacement. The later
implication pass scans whole positive implications once, adding an exact
consequent when its antecedent is already known. It stops at 128 hypotheses. [Context simplification](../crates/kamotsu/src/native_proof/context.rs)

**Records, fieldless enums and typed applications.** Ukehi reconstructs field
names, field carriers, constructor names and function signatures from the
checked declarations using the same names and types as the generated module.
A field observation belongs to one outer binder and its declared field.
Updating a field preserves all the others. Two records of the same type are
equal exactly when all their fields agree, including fields that are lists,
options and nested records. A conditional record selects the corresponding
branch for each projected field. Fieldless enum values have one tag per
constructor, constrained to the declared finite range. Matches must cover
the variants, optionally with a final wildcard. [Declaration table](../crates/ukehi/src/datatype.rs)

For outer options of other eligible carriers, a fresh proposition denotes
presence and a fresh value of the declared element type denotes the payload.
A universal of the form `∀ x, o = some x → P(x)` with a fixed option checks
`P` on its payload when present. Trusted observations of a specification
function have its declared result type. Identical applications share a
result. For two calls of the same function the verifier can derive equality
of their results under equality of every differing argument. This also
applies to propositional results through logical equivalence. The relational
translation uses up to four differing arguments per pair and other datatype
passes use one. If relational preprocessing fails on a context of more than
24 premises, it can retry with 24 whole premises selected by the dependency
rule above. Up to three comparisons per call, 24 congruence facts,
160 fresh observations, 131,072 visits and traversal depth 192 are supported.
[Datatype and application normalization](../crates/kamotsu/src/native_proof/records.rs)

**Integer options.** An arbitrary outer `Option Int` can be represented by a
Boolean presence tag and an integer payload. Two options are equal precisely
when their tags agree and their payloads agree whenever present. Supported
constructor, presence-test and match expressions use these same rules.
When a match produces data, its tag selects a branch and its `some` binder
receives the actual payload. An absent option places no constraint on its unused payload. The pass permits
32 fresh pairs, 32 nodes per copied payload expression, 65,536 visits and depth
128. Closed evaluation and right introduction run again on the simplified
goal. [Integer option simplification](../crates/kamotsu/src/native_proof/options.rs)

**Sequence lengths.** Each list binder has its own nonnegative length. A list
literal has its element count as length. An update preserves length at every
index, a push increases length by one, and concatenation adds both lengths.
These rules compose through supported operations and local bindings. A whole
positive equality premise between sequences of the same element carrier
implies equality of their lengths. A claim about equality of sequence contents
requires evidence about the elements. [Sequence definitions](../formal/lean/Makoto/Prelude.lean)

**Integer-list equality.** The verifier can assign each observed outer
integer-list expression an integer identity. In a concrete model equal lists
receive the same identity and distinct observed lists receive distinct
identities. A comparison from the claim also introduces an index. If the two
lists have the same length and differ, this index can be chosen in bounds at
a differing element. The verifier can specialize a positive pointwise
equality premise at this index with all its original guards. An equality in
a premise implies equality of lengths. Two literals compare element by
element. Replicated lists of the same positive length compare their repeated
elements, and all zero-length replications agree. Comparing a list with its
own point update checks whether the index misses or already holds the
replacement. A conditional chooses the comparison in its selected branch.
The observation pass permits 64 list expressions and 32 pairs, 192 nodes per
copied operand, 16,384 visits and depth 128. [Sequence comparison](../crates/kamotsu/src/native_proof/list_equality.rs)

**Sequence reads.** The contextual translation can represent an observed
integer-list lookup by a fresh integer. Out-of-range reads yield zero. A read
of an update yields the stored value when both indices coincide and the write
is in bounds. Otherwise it yields the old read. Equal observed indices in the
same sequence imply equal reads. A known index disequality can exclude the
hit case of an update, in either operand order. The verifier can follow positive
list aliases and compute concrete-index reads of integer literals with up to
128 elements. It can enumerate every possible index for literals of up to 16
elements. A repeated list yields its element at each in-range index. Appending
an element or another list selects the old prefix or appended portion at the
corresponding index. In `subrange(s,a,b)`, lookup at `i ≥ 0` reads
`s[max(0,a)+i]` when that source index is less than `b`. All other reads
return zero. The source list itself also gives zero past its end. A conditional
list selects its branch before looking up the element. The pass permits
48 symbolic read values, 128 derived facts, 16,384 visits
and depth 128. The enlarged context must also fit the lowering limits.
[Sequence read normalization](../crates/kamotsu/src/native_proof/reads.rs)

**Frame invariants and byte copies.** For an integer list updated at one
index, the verifier may specialize positive universal premises at the indices
observed in the conclusion. Each instance retains its complete implication,
including its range guard. Read-over-update distinguishes the written index
from every other index. A repeated byte-extraction expression can be represented
by one arbitrary integer in the outer scope. Different expressions retain
different representatives. The verifier can compare two lists by proving
length equality and equality of every in-range element. For an unclipped slice
it proves both endpoint bounds, the common width and the pointwise relation
with the actual source offsets. A point write outside a slice leaves that
slice, and any pure call receiving it, unchanged.

Boolean assignments and their guards can supply additional whole premises.
A tree beginning with the `guards` step runs this pass on the original
sequent before simplifying constructor assignments. Other trees retain their
ordinary initial constructor simplification.
The verifier extracts clauses from positive hypotheses and runs bounded unit
propagation. A trial assignment whose clauses contradict supplies its opposite.
A known option constructor can select its matching return arm. An arbitrary
payload introduced for a known `some` is tied to the original payload by
equality. A negated predicate on a `none` path supplies its whole regenerated
definition as a counterexample hypothesis. Each conjunct of a positive
postcondition requires its own checked evidence. The frame translation permits
4,096 binders and initial hypotheses, 131,072 input nodes, depth 192, 10
candidate indices, six selected frame instances, 12 supporting definitions,
and 1,024 final branches. Boolean propagation permits 192 variables, 1,024
clauses and 262,144 propagation steps. [Frame translation](../crates/kamotsu/src/native_proof/frames.rs) · [Guard propagation](../crates/kamotsu/src/native_proof/frames/guards.rs)

A positive universal asserting equal reads outside a half-open write interval
can establish a wider agreement on the same two lists. Two such universals
can establish agreement through a common intermediate list. The checker
requires each original write interval to lie within the claimed interval
and each original universal's length bound to cover the claimed indices.
It checks the identity of the intermediate list and the scopes of the lists
and endpoints. A contiguous interval of equal reads can also establish an
outside-write agreement when the range guards cover every claimed index.
The search considers at most 48 agreements and unfolds up to
24 positive predicate applications to obtain them. For a single read index,
`read_chain` can use up to 64 positive quantified equalities and 48 point
updates. Each link from a quantified premise retains up to six antecedents.
Every point-update link requires the write to miss the selected read.
[Composition of write intervals](../crates/kamotsu/src/native_proof/frames/encoding/chain.rs) · [Guarded read-equality paths](../crates/kamotsu/src/native_proof/frames/read_chain.rs)

**Pure calls after a point write.** The verifier can determine which reads of
one integer-list argument affect a pure call by interpreting its admitted,
regenerated body. Two executions have equal other arguments and equal list
lengths. Concrete integer expressions select known branches and resolve read
indices. An unknown guard requires both branches. Each recursive invocation
uses its complete domain test and off-domain default. A bounded universal
can inspect each of up to 32 concrete integer indices. A universal element
interval on the distinguished list adds a separate requirement that its truth
value agree between the two lists. A whole-list comparison, a forwarded list
whose declaration cannot be traversed, or a data-dependent read index prevents
this rule from deriving the equality.

For a point write, sufficient conditions are that its index lie outside the
span of all finite observations and that the old and new elements satisfy each
required interval. A positive whole-list range premise can establish the old
element bound, since an out-of-range write preserves the list. A new element
read from a list with a known range containing zero is also bounded at negative
and past-end indices. For example, a recursive eight-byte read on a sequence
of bytes can retain its value after a later header write. Writing 256 elsewhere
can change the domain test, and the equality then needs separate evidence.
The pass permits 64 calls, 8,192 evaluations, depth 160, 64 observed positions
and four element intervals per application. Each frame component considers up
to 24 applications and adds at most 12 call-preservation premises. [Finite read discovery](../crates/ukehi/src/footprint.rs) · [Point-write conditions](../crates/kamotsu/src/native_proof/frames/footprints.rs)

**Cell observations.** The verifier can unfold the source predicates in a
claim and handle each resulting conjunct separately. It can also enumerate
all constructors of a relevant generated enum with at most six variants.
For each conjunct, positive quantified equalities can relate different
offsets into different lists. The verifier specializes both sides at the
same in-scope witness and retains every original antecedent. A point write
supplies either the stored value, when the indices match and the slot is in
bounds, or the original cell, when the indices differ. Checked finite
footprints can also relate the results of pure calls. A rewritten conjunct
requires both its original path guards and the resulting assertion to
replay. The search admits at most 384 equalities and ten links per path.
[Cell observations](../crates/kamotsu/src/native_proof/frames/observations.rs)

At a constructor return, the verifier can use each conjunct of a positive
specification separately and split on a copy loop’s actual guard. Both
branches keep their original conditions. To relate reads at differently
written offsets, it can propose links between cells of the same list and
require an explicit proof that their original integer indices are equal.
Every pointwise path retains its range, shifted-copy and frame conditions.
[Return decomposition](../crates/kamotsu/src/native_proof/frames/accepted.rs) · [Index equalities](../crates/kamotsu/src/native_proof/frames/cells.rs)

For a one-step recursive calculation, the verifier can select up to four
nested conditional branches that contain the recursive call. Every selected
test becomes a separate arithmetic or domain obligation. Exact positive
equations for earlier calls may replace those values; the verifier expands
nonrecursive helpers from the current package. Integer normalization and
equality congruence then establish the executable update. Substitution
stops on a cycle, with a limit of 65,536 visits and depth 64.
[Guarded recursive calculations](../crates/kamotsu/src/native_proof/frames/recurrence.rs)

**Little-endian word reconstruction.** For a word of `8n` bits, where
`n` is 1, 2, 4 or 8, the verifier recognizes a base value of zero and
an unsigned bitwise OR of the preceding word with the next byte shifted
left by eight times its position. It checks the recursive call, the list
and start index, the exact byte offset, the shift, the modulus and word
width. Each regenerated domain condition must hold at every count, including
zero. A positive quantified equality supplies the byte at index `start+j`
as `(value / 2^(8j)) % 256`; every antecedent is checked at all `n`
positions. At step `j`, the existing low `8j` bits and the shifted digit
occupy disjoint positions, so their OR is `value % 2^(8(j+1))`. The value's
proved range `0 ≤ value < 2^(8n)` yields the final equality.
[Word reconstruction](../crates/kamotsu/src/native_proof/frames/packed.rs)

**Length-prefixed encodings.** The frame translation can preserve a previously
established encoding predicate across a disjoint write. The verifier checks
the complete regenerated wrapper and its callees. The variable-width arm must
identify its end as `at + W(v)` and use a predicate whose only list observations
are length, its full element-domain test and reads at the current byte. For
`v ≥ 0`, the width function must satisfy `W(v) = 1` for `v < r` and
`W(v) = 1 + W(v / r)` otherwise, for a literal integer radix `r ≥ 2`.
A recursive read is allowed only in that second branch, on the same list at
`at + 1` and argument `v / r`. Induction on `v` places every read in the
half-open interval from `at` to `at + W(v)`. The fixed-width arm uses the
analogous induction on a nonnegative width, with an empty interval at zero
and advancement by one byte when the width decreases by one. Each body walk
allows 1,024 nodes and depth 64. [Regenerated prefix schemas](../crates/ukehi/src/footprint/prefix.rs)

Application requires a positive encoding of the old list and a complete
pointwise agreement premise outside the write. The verifier checks the list
identities, every binder and the write bounds. Remaining obligations include
equal lengths, the original interval in bounds, nonnegative value, equal
unchanged scalar arguments, required element domains on both lists, and
disjointness of the encoded bytes and the write. The width equations and
mode selected by the original positive encoding determine which induction
applies. The verifier can separately identify an injective radix encoding
from the stricter body in which the last digit equals the nonnegative
value below the radix, and a continuation digit equals the radix plus the
low remainder and recurses on the quotient. The interval alone establishes
preservation across a disjoint write. The digit equalities permit uniqueness.
[Encoding preservation](../crates/kamotsu/src/native_proof/frames/encoding.rs)

A tag update can preserve a positive byte-field wrapper whose regenerated
body consists of its bounds, an admitted encoding predicate and a slice
equal to the field bytes. The verifier checks the exact old and updated
applications, both slice endpoints, the updated value’s element range and
that the update falls outside the prefix and data. [Byte-field preservation](../crates/kamotsu/src/native_proof/frames/field.rs)

For a source-defined fold of an interval, the verifier checks the base case,
the guard, the recursive call with the end decreased by one and the body’s
reads. Preservation requires agreement on every read and both applications’
domains. For shifted intervals it additionally requires a literal base,
equal interval lengths and a step whose only arguments are the previous
result and the byte at the new interval’s last slot. Under those conditions
induction uses relative positions in the two intervals. [Interval fold schemas](../crates/ukehi/src/footprint/fold.rs) · [Application obligations](../crates/kamotsu/src/native_proof/frames/transport.rs)

**Guarded sums.** Calls to the guarded sum schema in §1 on the same list can
share a fresh integer. A literal list of up to 32 integers yields the exact
sum on its domain and zero if an element lies outside `u64`. For a symbolic
point update, the verifier can add this conditional equality.

```text
all elements of s fit u64 ∧ 0 ≤ v ≤ 2⁶⁴−1 ∧ 0 ≤ i < len(s)
  → sum(update(s,i,v)) = sum(s) − get(s,i) + v
```

The equality follows by separating the replaced element in the finite sum.
The verifier obtains the element-domain condition from Ukehi's complete
quantified premise, elementwise bounds on a small literal list, or sufficient
bounds for the base and value of an earlier update. A symbolic sum may remain
an unconstrained integer where no applicable equation is available. The pass
allows 32 symbolic sums, 8,192 visits and depth 128. [Guarded sum normalization](../crates/kamotsu/src/native_proof/sums.rs)

**Sequence prefixes.** For an integer list `s`, the pinned half-open
`subrange(s, 0, len(s) − 1)` drops the last element. Its length is
`max(0, len(s) − 1)`. A fresh prefix list agrees with its source at each
observed in-range index. The ordinary zero default applies outside the
prefix, including at the original last slot. Point updates preserve length
and commute with dropping the last element. Updating a prefix yields the
same prefix exactly when the index misses it or the stored element already
equals the replacement. These rules can be iterated for nested prefixes.
Recognition requires the same length source after removing point updates from
both operands. The pass bounds fresh prefixes at 32, read observations at 48,
copied operand groups at 32 nodes and traversal at 16,384 visits and depth 128.
[Prefix normalization](../crates/kamotsu/src/native_proof/prefixes.rs) · [Pinned sequence operations](../formal/lean/Makoto/Prelude.lean)

**Packed words.** In an unsigned word of width `w`, masking the low `k` bits
of an integer with `2^k − 1` gives its Euclidean remainder modulo `2^k`, for
`0 ≤ k ≤ w ≤ 64` and positive width. An unsigned OR of `lo` and
`hi * 2^k` yields a word in `[0, 2^w)`. The verifier can equate the result to
`lo + hi * 2^k` when `0 ≤ lo < 2^k` and `0 ≤ hi < 2^(w−k)`. Either operand
order is supported. Two concrete operands can be masked and evaluated directly.
The pass permits 64 symbolic word results, 16,384 visits and depth 128.
[Packed word normalization](../crates/kamotsu/src/native_proof/packed.rs)

**Euclidean division.** For an eligible integer expression `n` and a positive
signed-128-bit literal divisor `d`, the verifier can introduce a fresh integer
`q` with the premise `d*q ≤ n < d*q + d`. The quotient is `q` and the
remainder is `n − d*q`. Repeated occurrences of the same dividend and divisor
share a quotient. Concrete operands use exact Euclidean division, including for
negative dividends. Division by one yields its dividend, and remainder by one
yields zero. This rule applies to the Euclidean operators on logic integers.
Source signed truncating division and remainder have distinct operations in the
prelude. The pass permits 32 fresh quotients, 4,096 visits and depth 128.
[Division normalization](../crates/kamotsu/src/native_proof/division.rs)

**Signed truncation.** For `q = Int.tdiv(x,y)` and `r = Int.tmod(x,y)` in the
pinned integer logic, division truncates toward zero. At `y = 0` the total
operations give `q = 0` and `r = x`. For a symbolic pair the verifier may
represent `q`, `r` and their matching product `p = q*y` by fresh integers.
Where the decomposition is used it imposes `x = p + r`, `p = 0` for a zero
divisor, the sign of the dividend on the remainder, and `−|y| < r < |y|`
for nonzero divisors. A literal divisor allows the linear equality `p = q*y`.
Repeated occurrences share these values. A concrete pair is evaluated with
checked arithmetic. The verifier can recognize the exact definition
`if x ≥ 0 then x / y else −((−x) / y)` using Euclidean division. It can also
use an established sign of the dividend to relate the two kinds of division.
An implication's sign premise applies only to its consequent. For a signed
machine word, each executable division or remainder has a `div_zero`
obligation excluding both a zero divisor and the minimum word paired
with `−1`. The pass permits 16 operand pairs, 32 nodes per operand,
32,768 visits and depth 128. [Truncating division](../crates/kamotsu/src/native_proof/truncation.rs) · [Pinned integer lemmas](../formal/lean/Makoto/Proof/Word.lean)

**Integer conditionals.** A nondependent integer `if c then a else b` over
the outer scope can be represented by a fresh `v` and the hypothesis
`(c ∧ v = a) ∨ (¬c ∧ v = b)`. Repeated occurrences of the same conditional
share that value. The pass permits 32 such values, 8,192 visits and depth
128. [Conditional normalization](../crates/kamotsu/src/native_proof/conditionals.rs)

**Fixed-width XOR.** The verifier evaluates `Makoto.bxor` with a literal width
from 1 through 64 and a literal signedness. It truncates integer operands to
that width, XORs their low bits and interprets the result according to signedness.
At a common width it combines literal masks and cancels identical symbolic
operands in pairs. A symbolic result has the corresponding signed or unsigned
integer range. When cancellation leaves one variable, recovering its original
integer value requires that variable to lie in the output range. The verifier
can also use a constant established by an earlier unconditional equality
premise. This normalization admits up to 64 distinct symbolic results,
16,384 term visits and a traversal depth of 128. Its derived binders and facts
also count toward the arithmetic lowering limits. [XOR normalization](../crates/kamotsu/src/native_proof/words.rs)

| Lowering limit | Maximum |
| --- | ---: |
| Outer binder declarations | 4,096 |
| Integer columns, excluding the constant | 64 |
| Goal hypotheses | 128 |
| Term visits | 4,096 |
| Term depth, with the root at depth zero | 128 |
| Expansion steps | 65,536 |
| Surviving branches | 128 |
| Inequality rows per branch | 128 |

## 4. Arithmetic replay and release

For each branch the embedded Makoto program MUST check that the weighted sum
has coefficient zero for **every** variable and a **strictly negative** constant.
For example, the rows of `x − 1 ≥ 0` and `−x ≥ 0` with weights `[1, 1]` sum to
`−1 ≥ 0`. Nonnegative weights preserve every inequality in a satisfiable branch,
so this result excludes that branch. Every branch must pass.

The host passes the sign and two magnitude words of each selected coefficient.
Zero-weight rows contribute nothing. The Makoto checker uses exact, bounded
integer arithmetic and permits at most 65,536 cells per matrix including its
constant column. The replay profile counts an interpreter fault, exhausted
budget, malformed evidence or an unsupported goal as a failure to establish
the obligation. Successful replay reports an empty axiom set. [Embedded Makoto checker](../crates/kamotsu/src/native_proof/kernel.mkt) · [Host adapter](../crates/kamotsu/src/native_proof/kernel.rs)

Proof search is untrusted. The Fourier–Motzkin producer proposes weights, and
the verifier regenerates every row and rechecks the weights without running
search or executing package scripts. The trusted code includes the frontend
and Core validation, Ukehi, every preprocessing rule in the selected
translation, the construction of the counterexample matrices,
the evidence decoder and host adapter, the Makoto checker and its reference
interpreter. Before the first matrix call, the interpreter adapter compares the
canonical Core digest of the embedded checker with the independently qualified
digest for this build. A mismatch prevents arithmetic replay. The toolchain
build digest pins those implementations. A verifier
MUST regenerate the typed terms and matrices with that build, including their
order, bounds and prelude semantics. The evidence supplies only the translation
selector, per-leaf choices for a composite derivation, and multipliers for that regenerated problem. Release retains the shared S0 gates, including an empty assumption
ledger, proof of every obligation, package policy, and reproducible artifact
checks for executable acceptance. `kamotsu proof-coverage --report FILE` reports
per-goal replay results, the base admission error if present, and the
`unadmitted_definitions` list with a reason for each refused declaration. Coverage alone cannot
authorize a release.

## 5. Profile `makoto-linear/4` [0.2]

`makoto-linear/4` with portfolio `linear-elimination/4` is the native profile for Ukehi
rules version 2 (D-193). The manifest selects the rule version. A 0.2 package cannot use
version 3. Search first tries the unchanged goal. Subsequent preparation attempts
set `prepared` on the evidence. Verification regenerates the original goal from source,
compares its digest, checks the profile, then repeats the indicated preparation. Evidence
supplies no transformed terms or bounds. Version 3 rejects prepared evidence.

The embedded checker still represents a magnitude in two 64-bit words. The translation
expresses literals above `2^126` in magnitude as `q · K + r`, with a shared fresh integer
`K`, hypotheses `2^120 ≤ K` and `K ≤ 2^120`, and `0 ≤ r < 2^120`. It requires
`|q| ≤ 512`. This covers the bound `2^128 − 1` and its integer negation step. The
translation itself requires no change to the checker or its audited Core digest.
Out-of-range arithmetic or an
exhausted proof budget leaves a goal open.

The executable types `BigInt` and `BigUint` use the `Int` carrier. Only
`BigUint` adds the condition `0 ≤ x`. Its subtraction and conversion from
other integer types must establish this lower bound before assuming it for
the result. Neither type has an upper bound. Both require a nonzero divisor.
Signed executable division truncates toward zero.

For a closed example with a `BigInt` or `BigUint` argument or result, the
[`computed` evaluator](../crates/ukehi/src/ground/big_examples.rs) can
reduce exact integer literals, negation, addition, subtraction, multiplication,
comparisons and simple conditionals before evaluating the surrounding
proposition. Specification division and remainder are Euclidean and require
a nonzero divisor here. The verifier regenerates the original closed claim
and checks its structural identity before this reduction. It retains the
original statement and digest. The reduction visits at most 4,096 nodes on
128 levels and limits each integer magnitude to 65,536 bits. On an unsupported
term or an exceeded limit, ordinary replay continues on the unmodified claim.
The limits on symbolic coefficients still apply to this evidence. Closed values
inside records and lists, truncated division, and contracts with wider
coefficients use the separate rule for integers of any size below.

For countdown admission the source walk visits all map and set operands
in order. Self calls in the receiver, key, member or value must decrease
under the original branch guards. The operation result is opaque to
the descent check. Membership contributes no lower bound and set size
is outside the supported measures. The separate walk of the emitted
declaration still requires the same nonzero recursive call count.
[Source projection](../crates/ukehi/src/countdown/source.rs)

The following trusted rules apply only to their stated term shapes. Preparation permits
48 fresh binders, 96 additional hypotheses and 262,144 node visits per goal.

- **Tags and projectors.** `tag(e) = k` facts are integer facts over a fresh variable per
  distinct `tag(e)` term, with `0 ≤ tag < variants`. Projector terms are opaque variables,
  except for the concrete reductions below or explicit equations in the goal.
- **Integers of any size.** `makoto-linear/4-big-integers/1` requires a
  prepared version 4 certificate. It applies to a goal with a literal above
  62 bits, a product of two nonliteral terms, or a division, remainder,
  power of two or bitwise operation. The preparation unfolds eligible
  definitions, opens leading implications and universals, and then takes
  the following steps in order.

  1. *Exact evaluation.* Replace a subterm without variables by its value in
     the logic. This covers integer arithmetic, Euclidean and truncated
     division by a nonzero divisor, comparisons, connectives, conditionals,
     options, projections of record literals, reads and lengths of list
     literals at an index in range, and calls of admitted declarations that
     reduce to a value. `pow2 k` is evaluated for `k` below 65,536. A bitwise
     operation is evaluated only at a width whose range contains both
     operands. The width of the arbitrary-precision operators,
     `(a·a + b·b + 1).toNat`, always does. A result above 65,536 bits, 192
     levels or 262,144 visits leaves the term as it is. That limit admits the
     product of two 16,384-bit operands. The list and tag rewrites of the
     ordinary preparation, described under *Lists* and *Tags*, follow.
  2. *Conditional factors.* Rewrite `x · (if c then a else b)` as
     `if c then x · a else x · b`, for at most 48 products. A product
     with a literal of at most 62 bits is left as it is.
  3. *Powers of two.* For each remaining term `pow2 k` whose variables are all
     variables of the goal, add `1 ≤ pow2 k` and `0 < k → 2 ≤ pow2 k`. At most
     eight terms receive these premises, in order of occurrence.
  4. *Corner bounds.* For a product `x · y` of two integer variables of the
     goal, where premises state literal bounds `a ≤ x ≤ b` and `c ≤ y ≤ d`,
     add `min ≤ x · y ≤ max` over the four products `ac`, `ad`, `bc` and `bd`.
     Only the first eight distinct pairs are considered, and a corner above
     65,536 bits omits the premise.
  5. *Quotients.* Name the quotient of a division by a fresh integer `q` when
     its operands mention only variables of the goal. The remainder becomes
     `n − d·q`, which holds for every `d`. For `s > 0`, Euclidean division
     gives `0 ≤ n − s·q < s`, and `0 ≤ q ≤ n` when `0 ≤ n`. Truncated division
     gives either `0 ≤ n`, `0 ≤ q ≤ n` and `0 ≤ n − s·q < s`, or `n ≤ 0`,
     `q ≤ 0` and `−s < n − s·q ≤ 0`. Division by a literal `−s` negates the
     quotient, and division by a literal zero is left as it is. Other literal
     divisors and powers of two have a known sign. Any other divisor gives one case for `0 < d`, one for `d < 0`, with the same
     bounds for `−d` and `−q`, and one for `d = 0`, where `q = 0`. A goal may
     name eight quotients.

     Known signs reduce these cases. The verifier reads them from the premises
     of the goal, split at conjunctions, and from nowhere else. A premise
     `k ≤ t`, `k < t`, or its mirror image with a literal `k`, shows `0 ≤ t`
     when the least value it allows is nonnegative, and also `t ≠ 0` when that
     value is positive. A premise `t ≠ 0` or `¬(t = 0)` shows `t ≠ 0`. The
     term `t` must equal the operand syntactically. A premise under a
     disjunction, an implication or a quantifier shows nothing. `0 ≤ n` leaves
     only the first alternative of truncation and makes the Euclidean bound
     on `q` unconditional, `d ≠ 0` removes the case `d = 0`, and
     `0 ≤ d` removes the case `d < 0`. With `0 ≤ n` and `0 ≤ d`, the quotient
     itself counts as nonnegative for the quotients named after it.
  6. *Constants.* Replace each remaining literal above 62 bits by
     `Σ qᵢ·cᵢ + r` with at most four terms, `|qᵢ| ≤ 2^32` and `|r| < 2^62`.
     The `cᵢ` are at most twelve fresh integers in increasing order, one for
     each literal that has no such combination of the smaller ones. A goal
     may have 64 such literals. For each `cₖ`, add `1 ≤ cₖ` and these premises:
     - Divide `cₖ` by the smaller constants in turn, the largest first, with
       quotients capped at `2^32`. A remainder `r` of at most 120 bits gives
       `cₖ ≤ Σ qᵢ·cᵢ + r` and its converse. A larger one gives
       `Σ qᵢ·cᵢ + 2^120 ≤ cₖ` and, when no quotient was capped,
       `cₖ ≤ Σ qᵢ·cᵢ + c₁ − 1`.
     - With `q` the quotient of `cₖ` by `cₖ₋₁` and at most 32 bits, add
       `cₖ ≤ (q + 1)·cₖ₋₁`.
     - For at most eight constants, add both inequalities between `cₖ` and a
       combination, within the same limits, of smaller constants and products
       of two of them.

     The verifier computes both sides of each premise from the literals before
     it adds the premise. A false one is an error.

  The prepared goal is checked with any translation of §3. This identity
  alone also admits `lifted_products`, as the translation, as a component or
  as a step of a tree. It extends `abstract`, where quantified propositions
  stay opaque. A product becomes a polynomial over the named expressions, with
  at most 32 terms of degree at most three. A factor that is a conditional or
  a quotient takes a name of its own and an equation with the named
  expression. So do both factors when their product passes these limits. Each
  monomial of degree two or three has a column. An omitted premise refuses the
  translation.

  Each branch then receives consequences of its rows. The original rows come
  first and are unchanged.
  - Two opposite rows are an equation. Solve each equation that has a unit
    coefficient for one name. Every monomial equals its expansion under the
    solution.
  - The pairwise products of at most eight names in use also take a column.
  - Add the square of `x`, `x + y` and `x − y` for each column `x · x` or
    `x · y`, and of a factor proportional to the other factor of its product.
  - Add the product of two rows under the solution, and of a square and a row,
    for at most 8,192 pairs.

  A consequence is omitted when one of its monomials has no column. A branch
  has at most 64 columns and 224 rows, and all coefficient arithmetic is
  checked. When the whole goal exceeds a limit, the translation applies to
  the 32, then 20, then 12 premises closest to the claim. The kernel checks the
  weights of the complete matrix. This translation requires no change to its
  audited Core.

  Soundness follows from one assignment. Take a counterexample to the
  original goal, give each `cᵢ` its literal and each `q` its quotient. Every
  premise of the goal holds there. So each rewritten term keeps its value,
  each added premise is true, and this is a counterexample to the prepared
  goal. It also satisfies every selection of the premises. In the lifted rows,
  give each monomial the product of the values of its factors. Every added row
  is a true equation, a product of nonnegative values or a square. A refutation
  of every branch therefore proves the original goal. The converse fails:
  the rows are a fragment of integer arithmetic, and a goal they do not
  refute stays open. In particular, an operation on two symbolic operands
  at a symbolic width is an opaque integer, and nothing follows from its
  operands beyond the stated premises.
  [Preparation](../crates/kamotsu/src/native_proof/linear4/big_integers.rs),
  [evaluation](../crates/kamotsu/src/native_proof/linear4/exact.rs),
  [lifted rows](../crates/kamotsu/src/native_proof/lifted.rs),
  [arithmetic facts in Lean](../formal/lean/audit/NativeProof/BigIntegers.lean)
- **Closed constructors.** Evidence tagged `makoto-linear/4-closed-constructor/1`
  requires `prepared = true` and a version 4 package. In the conclusion, reduce
  a tag or active payload field of an explicit constructor using the declarations
  of A1 §11.2. The helper, constructor head and arity must match. A projection of
  a record literal requires the declared field names in order. A vector literal
  must have the declared element carrier and a capacity equal to the literal
  list length. Its projections give that list and length. An unconditional
  outer equation may name a constructor or record. Follow at most 15 such
  bindings and leave guarded bindings and inactive projectors opaque. Reduce
  integer literal equalities and the resulting propositional guards. The
  original premises remain in place. This step requires 1 to 96 observations
  and at most 96 original hypotheses, followed by ordinary version 4 preparation.
- **Constructor equality.** `makoto-linear/4-constructor-equality/1` requires
  a prepared version 4 certificate. After opening leading implications and
  universals, the claim must equate a bound variable to a fully applied
  constructor of its declared payload enum, in either order. Recover the tag
  and the field helpers in declaration order from A1 §11.2. Require a matching
  constructor head and arity, no variables outside the opened scope and at
  most 96 fields. For `x = C(a₀, …, aₙ)`, check the conjunction of
  `tag(x) = index(C)` and every `field(C,i,x) = aᵢ`. A nullary variant
  needs only the tag. A field observation alone never identifies an active
  variant. The original hypotheses and ordinary version 4 preparation apply.
- **Guarded data.** `makoto-linear/4-guarded-data/1` requires a prepared
  version 4 certificate. For a Boolean join, the verifier checks the
  conjunction of two implications, one for each Boolean value. Each side
  substitutes only unconditional outer equations and equations guarded by
  that exact test. The original guard stays on the implication. A reached
  match instead requires a top-level tag equation for the declared enum.
  After reducing explicit constructors and following unguarded aliases, an
  implication may supply its equation only under the same tag test. This
  also selects the corresponding branch of a conditional in a view. A
  constructor can decide a leading guard directly. An inactive arm
  needs no payload. An active arm or a length bound exposed by a record
  projection may use unconditional element equations and the identity
  `concat [] xs = xs`. No equation under a
  different tag is available. The verifier copies only
  expressions without local binders or holes, with at most 128 nodes per
  copied equation and 12 rounds of substitution. It can discard premises
  by weakening. Both routes check the remaining claim under version 4.
- **Sequences of records.** `makoto-linear/4-record-sequences/1` requires
  a prepared version 4 certificate. All outer binders must be distinct
  integers, records of one declared type or lists of those records. There
  must be a list. Type-check the original terms before replacing each record
  carrier by `Int`. Indices may use integer literals, addition, subtraction
  and list lengths. Lists may be sliced or updated. A read produces a
  record. Scalar predicates compare indices and use conjunction or negation.
  Keep only complete scalar premises. The claim must be a scalar predicate,
  a positive equality of two elements or a positive equality of two lists.
  Never treat an element as an index. Unknown operators, record-specific
  fields and other types cannot appear in the translated terms. Bound the
  binders and premises to 96 each, term depth to 48 levels and the walk to
  262,144 visits.

  For a concrete valuation, map every record by the same arbitrary function
  to integers that sends the default value to zero. List operations commute
  with this map, including clipped slices, failed reads and out-of-range
  writes. A false scalar claim stays false. If two elements differ, an
  indicator for a non-default member of the pair distinguishes them.
  Lists differing at an index are distinguished the same way. Different
  lengths already differ under the constant-zero map. Thus every original
  counterexample induces an integer counterexample. The checker must prove
  the integer goal for all valuations.
- **Concatenating sequences of records.** `makoto-linear/4-record-concat/1`
  uses the same prepared version 4 evidence, sorts, positive conclusions,
  premise restrictions and bounds as the record sequence rule. The claim
  must contain a concatenation of two lists of the same declared record
  type. Concatenation produces a list of that type. Applying the same
  observation to the concatenated list gives exactly the concatenation
  of the two observed lists. In particular the boundary is still the
  length of the left list, including when either list is empty. This
  operator is unavailable under `makoto-linear/4-record-sequences/1`.
- **Record cases.** `makoto-linear/4-record-cases/1` requires a prepared
  version 4 certificate and a declared record in the original context.
  Open leading implications and universals with the usual scope checks.
  Conjoin the premises with the negated conclusion. Conjunctions supply
  individual facts. A conditional equation is available only after its
  guard holds in that case. Use a current equality to substitute matching
  terms without crossing binders. Reduce projections of declared records,
  same-field updates, active constructor observations, list literal lengths
  and empty-prefix concatenation. A push increases the length by one.
  Its element at the old length is the appended value. A read at a
  nonnegative index strictly below the old length retains the old element.
  Distinct list lengths imply disequality.

  A universal integer premise can supply instances at in-scope integer
  indices. For a premise `(∀i : Int, P i) → Q`, take a fresh integer
  `j` for that premise and use `P j → Q`. Every counterexample extends
  to this context. If `Q` is false choose a failing index, otherwise
  any integer works. Never invert this implication or identify witnesses
  belonging to different premises. Omitted premises weaken the context.

  Branch on both values of a Boolean or both tags of a declared two-variant
  payload enum. An integer below `n + 1` is below `n` or equal to `n`.
  A nonnegative integer below a literal in 0 through 4 can take only
  the listed indices, with no case at width zero. Each child receives
  its own facts. Only a contradiction in every case permits the residual
  goal `True`, checked under version 4. The verifier recomputes the
  cases from the original goal. It admits at most 96 original hypotheses,
  96 normalized facts, 256 nodes per retained formula, 16 case nodes,
  96 rounds per node and the ordinary preparation visit limit. A surviving
  branch or an exhausted budget leaves this preparation unavailable.
- **Finite collections.** `makoto-linear/4-finite-collections/1` requires
  a prepared version 4 certificate. After bounded unfolding, reconstruct
  the finite support of typed empty maps and sets through at most 64
  insertions, removals and domain projections per observation. A repeated
  key replaces its earlier binding. Compare only literal integers, Booleans,
  unit and lists of at most 256 scalar literals of the declared carrier.
  The order of distinct keys has no significance. Lookup, membership,
  finiteness, cardinality and extensional equality use the reconstructed
  support. For the guarded well-formedness clauses of A1 §11, check the
  original body at every present key and value. At every other point its
  guard is false. Discard all premises and check the simplified claim.
  There are at most 96 observations. A symbolic update, an unsupported
  literal or an incomplete point evaluation cannot justify a reduction.
- **Disjointness.** A `disjoint` goal is a disjunction of at most four linear atoms. It is
  proved by refuting the conjunction of their negations: one matrix per goal, with integer
  negations (`¬(a < b)` as `b ≤ a`, and `≠` split into two branches).
- **Lists.** `len(list_set l i x) = len l`. `len(list_splice l lo hi m) = len l` under
  `len m = hi − lo` and `0 ≤ lo ≤ hi ≤ len l`. `get(list_set l i x, j)` is case-split on
  `j = i`. A splice read is case-split on the three intervals. Each rule fires only on the
  exact term shapes emitted by ch. 04 §9.3. For a host write (ch. 04 §9.12 H3), the
  alias of a splice may be established by a top-level implication with exactly that
  window guard. Equalities between outer list binders propagate transitively. Every
  derived read and length fact retains the window and length conditions. A short read
  still leaves the entire authorized window unconstrained.
- **Contiguous projections.** If ordinary replay and the original preparation
  both fail, rules 2 permit a distinct evidence profile
  `makoto-linear/4-contiguous/1`, only with `prepared = true` in a
  `makoto-linear/4` package. Regenerate the opened goal. Require its
  unconditional conjuncts to establish
  `dst = splice(splice(src,a,b,left),c,d,right)`, `a = 0 ≤ b = c ≤ d = len src`,
  `len left = b − a` and `len right = d − c`. Endpoints can be shared through
  one intermediate equality. The matcher uses at most 96 conjuncts. It replaces
  closed observations of the two exact subranges of `dst` in the conclusion by
  `left` and `right`, and the corresponding observations of `src` by the
  original `list_slice` terms. No premise is replaced in this step. Require
  at least one changed observation and then rerun the usual version 4 preparation.
  The [list theorem and counterexamples](../formal/lean/audit/NativeProof/ContiguousSplice.lean)
  give the equations under these guards. Rust matching remains trusted. Evidence
  carries no alias, endpoint, source term or supplied equality.
- **Reads after a conditional splice.** A prepared rules-2 certificate
  `makoto-linear/4-joined-reads/1` in a `makoto-linear/4` package
  regenerates the opened premises. Require an unconditional disjunction
  `G ∨ H`. Under `G`, require `written = splice(old,lo,hi,reply)`,
  `merged = written`, `0 ≤ lo ≤ hi ≤ len old` and `len reply = hi − lo`.
  Under `H`, require `merged = old`. Each arm uses unconditional conjuncts
  and conjunctions directly guarded by that arm. For a closed read
  `get(merged,j)` assigned in an unconditional premise, establish
  `j < lo` or `hi ≤ j` under `G` by following at most seven variable
  equalities to additions of integer literals to the same base.
  Add `get(merged,j) = get(old,j)` and run the ordinary preparation.
  The matcher allows at most 192 unconditional conjuncts, 288 facts
  per arm, 768 splice/read pairs and 96 distinct new equalities.
  [The frame proof](../formal/lean/audit/S1/BlendCells.lean) allows
  arbitrary reply elements. The Rust recognition of these premises
  remains trusted. Evidence supplies only the ordinary replay payload.
- **Reads through nested branches.** The rules-2 profile
  `makoto-linear/4-branch-reads/1` requires `prepared = true` in a
  `makoto-linear/4` package. Regenerate the opened premises and require
  a disjunction among their unconditional conjuncts. Consider closed
  reads assigned unconditionally to variables. For each `get(current,j)`,
  try earlier reads of distinct list variables `old` of the same carrier.
  Trace the current list back to `old` at the fixed index `j` as follows.
  - Follow a variable equality or a splice assignment. For each splice,
    check the bounds, reply width and exclusion of `j` in the current
    context using the same literal-offset test as for a conditional splice.
  - At a join, require a disjunction `G ∨ H` in this context with an
    assignment to the requested version under each guard. In each arm,
    expose one layer of implications with exactly that guard and split
    conjunctions. Both paths must reach the same earlier list. No arm
    supplies facts to its sibling.

  Add `get(current,j) = get(old,j)` on success. The earlier read can have
  a different index. Using congruence to identify the two observations
  still requires equal indices. Require a new equation and run ordinary
  version 4 preparation. The bounds are 288 facts per context, 32 steps
  per path, 768 visits across all candidate pairs and 96 new equations.
  Exhausting a bound rejects this preparation. [The semantic proof](../formal/lean/audit/S1/BlendReadProof.lean)
  checks the steps. The [Rust matcher](../crates/kamotsu/src/native_proof/linear4/branch_reads.rs)
  remains trusted to reconstruct them. The certificate supplies no path.
- **Loop frame reads.** A prepared rules-2 certificate with identity
  `makoto-linear/4-frame-reads/1` in a `makoto-linear/4` package
  handles a direct equality between a closed read `get(current,j)` and
  a snapshot expression. Require an unconditional premise equating
  `get(previous,j)` to that same expression. Either equality may be
  reversed. Both lists must be distinct outer variables of the same
  list carrier, and the indices must be identical. Reconstruct the
  branch-read proof above from the premises alone, starting at
  `current` and ending at `previous`. Use the same limits of 288
  facts per context, 32 steps per path and 768 visits in total.
  On the first success add only `get(current,j) = get(previous,j)`,
  then run ordinary version 4 preparation. An exhausted bound or a
  missing path rejects this preparation. The claim selects the read
  to prove. It contributes no facts to either branch. The initial
  equality still needs its own proof on loop entry.
- **Signed quotient and remainder ranges.** The certificate identity
  `makoto-linear/4-signed-ranges/1` requires `prepared = true` in a
  `makoto-linear/4` package. Split the opened hypotheses into at most
  288 unconditional conjuncts. Select assignments `v = Int.tdiv x y` or
  `v = Int.tmod x y` to an outer integer variable. All variables in the
  application must be outer binders. Infer inclusive intervals
  `l ≤ x ≤ h` and `a ≤ y ≤ b` from these premises. Require `0 < a` or
  `b < 0` for each selected pair.
  - For a quotient, bound `v` by the minimum and maximum of the four
    quotients at `{l,h} × {a,b}`, each truncated toward zero.
  - For a remainder, set `m = max(|a|,|b|) − 1`. Use
    `max(min(l,0),−m) ≤ v ≤ min(max(h,0),m)`.

  Infer a literal's singleton interval and propagate intervals through
  addition and subtraction. Apply the same quotient and remainder rules
  recursively to operands built from earlier divisions or remainders.
  For a variable, intersect direct literal
  bounds `c ≤ v` and `v ≤ d` with any interval derived from the first
  assignment `v = e`. Require both bounds and a nonempty intersection.
  The [interval pass](../crates/kamotsu/src/native_proof/linear4/intervals.rs)
  allows 96 recursive visits for the whole right-hand side of each
  candidate assignment. Use checked signed 128-bit arithmetic. An
  unavailable bound, a divisor interval containing zero or a failed
  corner or absolute value calculation supplies no range for that pair.
  Compute all ranges from the original conjuncts before adding any of
  them. Append each pair of bounds as one conjunction and run ordinary
  version 4 preparation. Require at least one such pair. The shared
  preparation limit is 96 added facts. The bounds leave the executable
  division and remainder domain checks in place.
- **Loop frame reads at bounded offsets.** The certificate identity
  `makoto-linear/4-offset-frames/1` requires `prepared = true` in a
  `makoto-linear/4` package. Use the loop frame rule above, with the same
  snapshot, equal index, list carriers, branch coverage and limits. For
  every splice, require `0 ≤ lo ≤ hi ≤ len old` and
  `len reply = hi − lo` in the active path. Match the watched index
  `j = base + k` with a literal `k`, or use a bare variable as `base`
  with `k = 0`. Establish either `k < lower(lo − base)` or
  `upper(hi − base) ≤ k`. Equality at the exclusive upper end is safe.

  To infer these relative bounds, give an exact occurrence of `base`
  offset zero. Follow the first matching variable assignment. For
  addition, try carrying the base through the left summand first. If
  that relative bound is unavailable, try the right summand. For
  subtraction, only the left operand may carry the base. Bound the
  other operand absolutely using the signed interval rules above.
  Allow 48 recursive visits per endpoint, using only facts in this
  path. Every path must preserve the watched read. Append the first
  successful frame equation and run ordinary version 4 preparation.
  The certificate carries neither a choice of path nor an interval.
- **Vec.** `len(v.elems)` and `cap v` are integer variables with `len ≤ cap` from `wf`.
- **Nonempty vector slices.** `makoto-linear/4-vector-slice/1` requires
  a `makoto-linear/4` package and `prepared = true`. Search tries this route
  last, retaining the earlier preparations and their priority. The entire
  conclusion must be `len (Makoto.V2.list_slice v.elems lo hi) > 0`.
  The [matcher](../crates/kamotsu/src/native_proof/linear4/vector_slice.rs)
  requires bare variable references. Each referenced identity must have
  exactly one outer declaration, with carrier `Vec Int` for `v` and
  `Int` for the two endpoints. Keep the original ordinary hypotheses and
  strengthen the conclusion to `0 ≤ lo ∧ lo < hi ∧ hi ≤ len v.elems`.
  The verifier regenerates this goal from the original, digest-bound
  obligation and checks its arithmetic witness. No bound is assumed.
  The [length proof](../formal/lean/audit/NativeProof/VectorSlice.lean)
  establishes sufficiency and gives a counterexample for removing each
  test. Capacity alone cannot establish the upper bound. A
  [source check](../formal/lean/audit/NativeProof/runner/src/sources.mkt) compares
  the matcher and lifts its arithmetic condition into Lean. The Rust
  implementation, ordinary goal construction and arithmetic translation
  remain trusted.
- **Nonempty slices of record fields.** `makoto-linear/4-field-slice/1`
  requires `makoto-linear/4` and `prepared = true`. This is the last
  preparation tried. The complete claim has the form
  `len (Makoto.V2.list_slice field lo hi) > 0`. The
  [matcher](../crates/kamotsu/src/native_proof/linear4/field_slice.rs)
  walks one to 32 named projections from a uniquely declared variable,
  using the datatype table. Each field name must be unique in its record
  and the terminal type must be `List Int`. Both endpoints must be bare,
  uniquely declared `Int` variables. Search the original hypotheses in
  order, descending only into conjunctions, left first. Use the first
  equality `len field = N` with that exact field and a nonnegative
  integer literal on the right. The scan visits at most 262,144 terms.
  Preserve all binders and premises and replace the claim with
  `0 ≤ lo ∧ lo < hi ∧ hi ≤ N`. Verification recomputes the projections,
  literal and inequalities and checks the arithmetic certificate. A
  missing premise or exhausted scan leaves this preparation unavailable.
  The [receipt proof](../formal/lean/audit/NativeProof/FIELD-SLICES.md)
  uses both original statements in the nested Copy package.
- **Guarded push.** `makoto-linear/4-guarded-push/1` requires a prepared
  version 4 goal with a guarded sequence push. Project equal vectors to equal
  lengths, a push to the old length plus one, and enum equalities to tag
  equalities. Require matching carriers and the declared constructor tags.
  Replace only an equality premise or the consequent of a single implication.
  Each guard stays in place. Neither the guard nor the conclusion is projected.
  In particular a fallible push cannot extend the length on its failure path.
  See the [projection lemmas](../formal/lean/audit/NativeProof/GuardedPush.lean).
- **Deterministic results.** `makoto-linear/4-host-equality/1` requires a
  prepared version 4 goal equating two outer binders of the same carrier.
  The verifier recovers applications of the same opaque function from the
  premises. Match the arguments structurally or by unconditional equalities
  of outer binders of the same carrier. Only bare binder arguments use
  these equalities. Compound arguments such as prefix expressions must
  match structurally. For `Env.lookup` the arguments are
  the captured bytes and key, and only the scalar result is related. For
  `Host.os_x25519_public` the output equation is conditional on success.
  To compare whole buffers, the written range must cover each entire buffer.
  Require all guards from both observations as the new conclusion. No guard
  is assumed. The [congruence lemmas](../formal/lean/audit/NativeProof/HostCongruence.lean)
  rely on the primitive contracts and establish no cryptographic property.
- **Other H4 writes.** `makoto-linear/4-crypto-equality/1` uses the same
  guarded congruence and full-window checks, restricted to X25519 shared
  secrets, ML-KEM-768 public keys and decapsulation, ChaCha sealing and
  opening, Argon2id and BLS signing. Require the same opaque symbol with
  its declared arity and compare every argument in order. Counted slices
  contribute both the used prefix and the count. A proof of equal written
  bytes does not identify the status or any unwritten suffix. The embedded
  [contract reader](../crates/makoto-front/src/intrinsics/crypto.rs)
  checks the status range, the write endpoints, the success guard and
  the input projections against the operation's signature.
- **Products.** Each product `x · y` of two non-constant atoms becomes one opaque variable
  `p`, shared by its occurrences, with the four McCormick inequalities
  `p ≥ x_L·y + x·y_L − x_L·y_L`, `p ≥ x_U·y + x·y_U − x_U·y_U`,
  `p ≤ x_U·y + x·y_L − x_U·y_L` and `p ≤ x_L·y + x·y_U − x_L·y_U`. They are linear in `x`,
  `y` and `p`. The constant bounds `[x_L, x_U]` and `[y_L, y_U]` are the tightest of the
  atom's `wf` range and top-level literal bounds, including strict bounds and bounds
  inherited through equal integer binders. The minimum and maximum of the four corner
  products also bound `p`. Each inequality follows from a product of two non-negative factors, such as
  `(x − x_L)(y − y_L) ≥ 0`, so each is a valid integer fact. The rule fires only when every
  bound and corner product is below `2^129` in magnitude before the wide-literal split.
  Otherwise `p` stays unconstrained and the goal may remain open. This discharges the
  overflow goals of `u64 × u64` products and narrower products computed in `u128`, which
  is the pattern of fees and amounts (ch. 09 §4, packages 1 and 6). For two literal
  factors, preparation computes the exact mathematical product when each factor and
  the product are below `2^129` in magnitude. Interval reasoning alone cannot prove
  divisibility.
- **Further map and set rules (planned).** The bounded lookup and closed-value cases
  below are implemented. For undecided keys, `Map.get (Map.insert m k v) k'`,
  `Map.get (Map.remove m k) k'` and
  `Map.contains` of either are case-split on `k = k'`. `Map.len (Map.insert m k v)` is
  `Map.len m + (if Map.contains m k then 0 else 1)`, and similarly for `remove` and for
  sets. Key equality is an integer atom for integer keys. For byte-sequence keys it is a
  Boolean atom, decided by evaluation only when both keys are closed. Each rule fires only
  on the exact helper terms of A1 §11.
- **Unsupported.** Map and set reasoning beyond these rules (extensionality, `dom`
  comprehension), quantified facts over projectors, nested quantifiers (K0207, as in
  version 3), and trait-law instantiation inside a matrix are not supported. A trait law
  is used by calling it as a lemma in a `proof` block, which gives a ground instance.
  Unsupported goals stay open. A 0.2 release requires complete native replay.

Qualification follows AGENTS.md: a supported goal, a false goal and malformed evidence for
each new rule, and a build-and-verify round trip of all seven acceptance packages of
ch. 09 §4 with the Lean installation hidden. The round trip is the usability gate: a
feature whose acceptance package leaves an obligation open under this profile is not done
(ch. 09 §7).

### Closed collections and records

The prepared profile `makoto-linear/4-closed-store/1` evaluates a rules-2 conclusion
with no outer binders. Replay starts with an empty environment and ignores hypotheses.
A successful evaluation must reach a map, set, vector or generated recursive record
guard. Replay reduces the conclusion to its computed truth value and sends that
proposition through the ordinary arithmetic checker. The certificate supplies only
the usual evidence for the prepared goal.

A call uses the admitted Ukehi equation in a fresh environment, including its
domain test and off-domain result. Parameter and result carriers must agree.
For an owned optional link, Ukehi regenerates one layer of the declared record
predicate. A present child must satisfy its own guard and any link refinement.
Evaluation follows the selected branches of conditionals and option matches.

Map and set values start empty and have exact finite support. Insertion replaces
any previous binding for the same typed key. Removal deletes it. Equality compares
support and corresponding values, independent of insertion order. The domain of a
map is its key set, whose length counts distinct members. Record equality compares
fields in declaration order, including both vector contents and capacity.

The supported universal statements range over the keys and values satisfying
`get(m,k) = some v`, the members of a set, the payload of a present option, or
integers in `lo ≤ i < hi`. Each guard must use the exact quantified variables.
Replay computes the collection or endpoints outside their scope and checks each
required instance. An empty range needs no instances.

Evaluation has a budget of 2¹⁸ term visits and expanded value nodes. Depth is at
most 96 from the root, width at most 128 for collections, integer ranges, fields,
arms and argument lists, and a value has at most 4,096 nodes counting shared
subtrees at each use. Integer operations must fit signed 128-bit arithmetic.
An unsupported reached term, failed carrier check, out-of-bounds sequence read
or exhausted limit leaves this preparation unavailable.

### Record paths

The prepared profile `makoto-linear/4-record-paths/1` checks the entire
conclusion on each reached path. Each premise is a fact on that path.
Preparation can discard whole conjuncts of positive premises. A guarded
equation becomes usable when the guard is established. Substitution uses
equalities between expressions with only outer free variables. At loop
exit, `a ≤ b` together with `¬(a < b)` also gives `a = b`.

Replay reduces field projections, updates, constructor observations and
selected option arms. For a list literal, length is its number of
elements. A read at an integer literal `i` selects element `i` only if
`0 ≤ i < length`. The elements themselves can be symbolic. Other reads
cannot use this reduction.
A specification call can supply a projection, a
forwarding call on a variable or projection, or a bounded nonrecursive
match from its admitted equation. The domain of a map at a key is
`isSome` of that map's lookup at the same key. A read from an empty map
returns the typed absent value. At the written key a read through
insertion returns the inserted value and a read through removal returns
absence. At a provably distinct key both updates preserve the old lookup.
The comparison uses reflexivity or an established equality, inequality
or negated equality in either orientation. Distinct variable names alone
leave the comparison unresolved. A goal with only map and list binders
must contain a lookup or domain operation in its claim to use this rule.

Appending the element at
`i` to the prefix ending at `i` gives the prefix ending at `i + 1` only
with facts for both `0 ≤ i` and `i < len` on this path.

An unresolved option split checks both absence and presence with a
fresh payload of the declared carrier. Splitting a positive disjunction
requires success under each alternative. Each path must establish the
conclusion or reach a contradiction. The checker allows 384 original
binders, 96 simultaneous facts, 256 nodes per retained term, 48 reduction
rounds per state and 16 states in total, counting the root. Failure to
resolve a path leaves the rule unavailable.

### Structural result ranges

The prepared profile `makoto-linear/4-structural-wf/1` derives the
`wf` of a map or record result from validated specification expressions
in a program with a map-valued specification function. Ukehi collects
the admitted equations first, including cross-module callees. It
regenerates the raw body, the result predicate and the nontrivial
parameter predicates. Replay checks the carriers and an injective
correspondence of bound variables, compares the required predicates
against the initial hypotheses in order, and matches the entire claim.
Additional hypotheses may be ignored.

Map insertion preserves finite support and requires a well-formed key
and value. Removal preserves the property for any key. Branches must
preserve the result range in every arm. The other rules cover checked
inputs and bindings, record fields and construction, array and vector
literals, vector views, and sequence reads whose carrier default also
has the required range. An arbitrary mathematical integer may supply
a let binding since its range predicate is true.

Calls to unguarded functions require range proofs for the arguments
and body. A recursive map fold must have a separately admitted descent
proof, a domain guard including every nontrivial parameter range, and
an empty map on guard failure. Induction on the admitted rank gives
the range of every recursive result. The raw body is checked separately
for the declaration obligation. This rule establishes neither termination
nor the preconditions of individual calls. It gives no key-specific
lookup or user-defined invariant.

At most 64 rules are retained. Each range traversal is limited to depth
64, 32 parameters per function and 32,768 node visits. The scoped
comparison allows depth 128 and 131,072 visits. Unknown expressions and
exhausted bounds fail the derivation. For both profiles the verifier
regenerates the derivation before checking ordinary arithmetic evidence
for the resulting true proposition. The certificate cannot choose a
branch, a hypothesis, a match substitution or a callee body.

### One linked fold step

The prepared profile `makoto-linear/4-fold-step/1` checks the equation for
a nonempty history. The left side must be an admitted function applied to
a map and `Some(n)`. Its result has the same map type. The function's
actual domain must consist of the map guard and a universal implication
from the history's equality to `Some(w)` to the payload guard. By
injectivity of `Some`, the latter guard at `n` suffices. The two ordered
hypotheses must match the instantiated guards.

The in-domain body must bind the history, then match that variable with
a `None` arm and a `Some` arm. Replay compares the entire recursive call
in that arm to the right side under the map and payload bindings. It
cannot reuse a variable from the discarded guard or the local history.
Each scoped comparison allows depth 128 and 32,768 visits. Nothing here
unfolds the recursive call on the tail or discharges termination.

### Inverse map updates

The prepared profile `makoto-linear/4-map-cancel/1` checks that two
successive writes at a single key restore the original mathematical map.
The original map, key and supplied values must be variables of the
required carriers. The first write may insert or remove. For the last
write, inserting a saved value requires a positive hypothesis that the
original lookup at this key was that value. Removing requires a lookup
of `None` or absence from the domain. At every other key both updates
preserve the lookup. These cases establish equality by extensionality.

For a saved optional vector, the last write may be a helper call.
Replay checks its admitted signature and instantiates its entire body
without capture. It must insert the saved vector's sequence in the
`Some` arm and remove the key in the `None` arm. One positive hypothesis
must match on the same option and establish the corresponding original
lookup or absence in each arm. The checker accepts up to 96 binders and
96 hypotheses. The body traversal allows depth 128 and 4,096 visits,
with at most 128 nodes per actual argument.

Both profiles require version 4 prepared evidence. Failed comparisons,
unsupported shapes and exhausted bounds leave the rule unavailable.
Replay repeats the structural checks against the original obligation
before checking the arithmetic witness for the resulting true proposition.
Neither rule establishes physical bucket layout or key uniqueness.

### Map update laws

The prepared profile `makoto-linear/4-map-updates/1` checks an equality
of mathematical maps in either orientation. A write inserts a value or
removes a key. The original map, each key and each inserted value must be
outer variables with the corresponding carriers. Replay accepts up to 96
distinct binders and 96 premises. It checks one of three identities.

- Two writes commute when a complete premise states that their keys
  differ, in either order. Both writes must occur unchanged on the other
  side, in reverse order on the same map. Different variable names alone
  do not establish disequality.
- Two writes to the same key variable equal the final write to the original
  map. The write kind and any value of the last write must match exactly.
- Removing a key preserves the original map when a complete premise
  negates membership of that key in the domain of that map.

These identities follow by evaluating both sides at each written key and
at every other key. The verifier reconstructs the comparison from the
original obligation before checking the arithmetic witness for truth.
Unsupported shapes, missing premises, duplicate binders and exhausted
bounds leave this rule unavailable.

### Finite function contracts

Under rules 2 a total, non-generic free function may declare a finite
set of equations on its head. For a separate specification, put the
attribute on the declaration. For example,

```makoto
#[contract_cases("(0) => ((),1)", "(1) => ((),2)")]
fn advance(x: &mut u8) {
    if x < 2 { x = x + 1; }
}
```

The left tuple fixes **every** executable input in formal parameter order,
including the entry values of shared and exclusive references. The right
tuple fixes the result (including `()` for unit), followed by all exclusive
reference exit values in formal parameter order. The implication applies
when the ordinary preconditions and its input equations hold. Inputs
outside that set retain the ordinary contract. Adding an equation is a
strengthening. Removing one, changing its conclusion or rearranging the
positional layout of a participating record or enum breaks compatibility.

Each equation uses a single ASCII ` => ` separator. Values use canonical
decimal integers in range, `true`, `false`, `()`, `None`, `Some(v)`,
records in field order `(a,b)`, zero-based enum ordinals `#k` or
`#k(a,b)`, and lists `[a,b]`. A singleton tuple has no trailing comma.
Equal consecutive list elements form one maximal run `x;n` if `n > 1`.
Inputs are decoded using the exact formal types and re-encoded. Results
are compared to the canonical encoding of the typed outputs. Duplicates,
malformed data and false equations fail generation even for unused cases.

Ukehi checks each equation on the validated Core in isolation, before
caller reasoning. No partial function, intrinsic, test, effect, scratch
argument, spawn or lock may occur in that call closure. The function
takes no ghost parameters. Each case has the deterministic interpreter
limits in `makoto-interp/src/normalization.rs` and shares a budget of
500,000,000 steps across the program. Ordinary safety, termination,
precondition and postcondition obligations remain. An equation supplies
no assumption to the proof of its own function.

For an eligible nullary test (section 6.1), propagate exact values through local
operations. Resolve a call only by matching **its declared input tuple**,
binding its result and applying ordinary mutable write-back. Never enter a
callee frame in this transfer. Ignore assertion propositions during
transfer. A missing equation, stuck execution or exhausted transfer drops
the entire refinement. The bounds are 2,000,000 steps, 65,536 calls,
4,096 states per assertion and 2,000,000 projected value nodes per caller.

At a direct assertion add the disjunction of the reached states, each
projected to equalities for the current SSA versions of the locals used
by the assertion. A completed transfer with at least one call and no
visit to the site gives the empty disjunction, false. A loop exit
cannot stand in for earlier iterations. Keep the original assertion and
its other premises. The verifier derives the disjunction from source,
never from evidence.

`makoto-linear/4-finite-contracts/1` identifies the prepared proof when
the positive hypothesis suffices. Split its disjunction, bind the
distinct outer variables in each conjunction to typed ground values
and reduce the original proposition under **each** environment with
the bounded evaluator for admitted definitions. Only success on every
alternative prepares `True`. Replay its ordinary linear certificate.
The checker rejects a changed selector or missing `prepared` flag for
this preparation. If reduction is unavailable, the normal portfolio
can still try the implication. No case data, execution trace or expected
assertion result is accepted from the proof object.

### Pure contract models

Under rules 2 a `contract_model` declares the following relation.
For every well-typed tuple of original arguments satisfying the function's
preconditions, on normal return the tuple consisting of the result and
each final mutable argument in parameter order equals the output of
the pinned model on that input. The model is a pure Core program with
entry function zero. Agreement is checked by **definition identity**.
A different algorithm, even one computing the same mathematical function,
needs a separate compatibility review.

The declaration contains exactly one `sha256:` digest. Its payload is the
[canonical graph](../crates/makoto-core/src/contract_model.rs) tagged
`makoto.contract-model.v1` in the Makoto Core digest domain. Starting at
the declared function, number reachable functions, borrowed constants
and named layouts in discovery order. Retain executable locals, parameter
modes, types, ordered fields and variants, values, operations, destinations
and control flow, including untaken branches and recursive edges. Erase
proof-only statements and arguments, local and function names, sites and
spans. Preconditions, refinements, invariants, decreases clauses and
ordinary postconditions keep their own proof obligations. A pin cannot
establish any of them. Interface compatibility preserves an existing pin
and the layout of its boundary types.

As with finite equations, a pure dependency with a 0.1 manifest may
carry this declaration into a rules-2 package. A rules-1 root cannot use
it and receives `U0009`. Validate the whole pure call closure as for
finite contracts. A missing
definition, unsupported node, malformed or mismatched pin fails declaration
checking, even for an unused function. No argument tuple, test identity
or execution trace participates in the commitment. The Core field
`contract_cases` holds one reserved `model:sha256:…` entry for this form.
A source equation cannot use that prefix.

For eligible nullary test callers, use the same state transfer as for
finite cases. At a call with a checked pin, instantiate the model by
executing the identical pure definition on the exact typed arguments.
Check the result and all mutable outputs, then apply normal write-back.
Each application uses the normalization limits, including 100,000,000
steps and depth 2,000. All such applications share 500,000,000 steps
per caller. Any failure discards the entire projection. The proof
portfolio may still try the ordinary obligations. Non-test callers use
the separate symbolic rule below.

If a completed transfer used any model application, its projection has a
distinct origin. When ground reduction establishes the assertion in
every projected state, `makoto-linear/4-contract-models/1` with
`prepared = true` selects that reduction. The verifier regenerates the
projection, checks its origin, repeats the reduction and checks the
serialized linear witness for `True`. Neither the finite selector nor
the base profile may substitute for this selector. Calls resolved only
by finite equations keep their existing selector.

### Symbolic callers

Under rules 2 a call in an ordinary function can use the checked model
without a concrete argument tuple. Use the entry snapshot from
[§9.3 of the verification rules](04-verification.md) after proving the argument
checks, disjointness, requirements and any recursive descent. Relate
the results to the ordinary fresh call symbols before write-back. A
non-unit result comes first, followed by the final mutable referents
in parameter order. The rule neither reads the target assertion nor
executes the enclosing function on sample inputs.

1. For an earlier completed call to the same function that dominates the
   current call, add the implication from pairwise equal inputs to
   pairwise equal outputs. Identical terms need no equality premise.
   A join retains the common incoming call history. This rule works
   independently of the size of the callee body.
2. [Symbolically execute](../crates/ukehi/src/symex/symbolic_models.rs)
   the pure model from its actual inputs. Use fresh identities for
   internal versions. Reuse the existing rules for assignments, guarded
   joins, checked operations and loop cuts. Ignore ghost steps during
   expansion. The original function still checks them. The checked pin
   covers the reachable helpers, so they can be expanded recursively.
   A recursive edge or unavailable helper expansion retains the ordinary
   call summary. Loop invariants, termination and helper contracts are
   checked separately in the original bodies.
3. At each normal return, conjoin the path facts with equalities for
   **all** of that path's outputs. Add the disjunction across returns.
   For a single path add its conjuncts directly. Variables shared by a
   common prefix keep one identity. Variables private to an untaken arm
   are unconstrained on the taken path. The caller's own joins retain
   the guards on these facts. Never use a proper subset of the exits.
4. Limit expansion to eight active bodies, 256 statements across a
   caller, 256 locals per expanded function, 64 parameters per call,
   16 return paths per expanded body and 512 binders per return.
   Charge the return facts, outputs and space for their connecting
   equations against an expansion budget of 8,192 term nodes. The
   final statement can grow further when the caller joins paths.
   Congruence keeps at most 16 observations on a path and charges input
   terms and generated comparisons against a separate 8,192 nodes.
   Exhaustion omits the unavailable inference. An unproved obligation
   stays open.

The canonical goal contains these premises and their fresh binders.
Its normal statement digest includes them. Ordinary selectors first try
the stronger goal obtained by dropping the model premises and their
private binders. Only `makoto-linear/4-symbolic-models/1` with
`prepared = true` may use the full symbolic goal. It requires an actual
model premise and applies the version 4 preparation and serialized
witness checks to the original claim. The verifier reconstructs the
partition from Ukehi. Evidence supplies no bodies, argument valuations,
guards, or extra assumptions.

## 6. Closed test assertions

`makoto-linear/5` is an explicit Makoto 0.2 root profile with Ukehi rules
3, kernel version `5` and portfolio `linear-elimination/5`. An existing
recognized modular lock keeps the modular profile. Neither an imported
manifest nor a supplied certificate alone can select closed tests. Verification
uses the presented profile and the source root independently of local
producer preferences. The default and the meanings of profiles 3 and 4 stay
unchanged. Switching between the modular and closed-test rules requires a
full proof before replacing a lock by a partial update.

### 6.1. Eligibility and identity

Use the [Core scan](../crates/makoto-core/src/closed_test.rs) on the
validated program. The entry is a parameterless `#[test]` returning unit,
with no preconditions, ghost locals or ghost statements other than direct
assertions. Ordinary branches and loops can contain direct assertions. Scan
the whole static call closure, including untaken branches. Require total,
effect-free functions with Core bodies, no intrinsic calls (including pure
host operations), scratch arguments, spawns, locks or calls back to the
entry. Helpers keep all their modular obligations. Their erasable proofs do
not participate in reduction.

[Ukehi](../crates/ukehi/src/closed_test.rs) assigns each eligible assertion
its original obligation ID and the single canonical statement specified
in [chapter 04 §10](04-verification.md#10-closed-test-assertions-under-rules-3-02-opt-in).
Encode it as the canonical JSON below, with `M` replaced by the full
rules-2 statement string, `P` by the linked Core digest and `I` by the
obligation ID. The producers cannot choose the set of eligible sites.

```json
{"or":[{"modular":"M"},{"all_assert_visits":{"core":"P","obligation":"I"}}],"profile":"makoto-linear/5"}
```

Use the A1 §9 goal digest with rule number 3 for this statement. All
other statements keep rule number 2 and their original goal digests. The
package base binds the resulting complete ordered list. Proof coverage
also records `modular_goal_digest` at every eligible site, independent of
which disjunct succeeds. The Lean rendering of the first disjunct remains
separate from this native statement.

### 6.2. Evidence and replay

First try the entire profile-4 modular search on the original implication.
The arithmetic checker, preparation selectors and weight schema in §5
apply unchanged to that disjunct. The certificate binds the actual package
base, obligation ID and goal digest, including the new statement where
applicable. A reduction is a separate top-level receipt with exactly the
following fields, canonical UTF-8 JSON, and the same 1 MiB size limit.

| Field | Required value |
| --- | --- |
| `profile` | `makoto-linear/5` |
| `translation` | `closed_test` |
| `base`, `id`, `goal` | The regenerated base, obligation ID and goal digest |
| `test_reduction` | An object with exactly `steps` and `visits`, both unsigned 64-bit integers |

The [verifier](../crates/kamotsu/src/native_proof/closed_test.rs) checks
eligibility, canonical bytes and bindings, then independently
[reduces the test](../crates/makoto-interp/src/normalization.rs) from
empty entry. It checks all direct assertions, requiring strict true on
every visit, including repeated loop visits. It requires normal completion
and compares the complete statement count and the selected site's visit
count with the receipt. No receipt supplies code, inputs, step limits,
branch choices, projected values or a verdict. One verifier may reuse the
complete result for several sites in the same test and regenerated program.
The producer has a separate evaluation cache.

Allow 100,000,000 executable steps, call depth 2,000, no workspace or
output, and 2,000,000 steps and depth 1,000 per specification evaluation.
An unsupported operation, allocation, fault, false or unknown assertion,
or exhausted bound makes this proof route unavailable. Dynamic test
reports and truncated diagnostic records confer no proof. The reduction
cannot serve as a premise, arithmetic component or proof of a callee
contract, safety check, loop invariant or declaration example.
