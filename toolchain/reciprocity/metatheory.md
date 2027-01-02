# Soundness of native dependent replay

**The implementation proof is open.** The independent checker derives
typing and semantic validity from traces of the small kernel in plain
and certificate modes, the archive and the joint reader. The small
kernel proof follows the entry point projected from the generated C
through mode selection, input buffering, marker writes, arena
initialization, all eleven primitive registrations, trivia scanning
and numeric dispatch in the command loop. For each registration, the
checker proves that every successful parse of its literal produces the
specified type. It also proves the typing and meaning of a primitive
read from the completed vector in a reachable signature. For a fixed
primitive just returned by the compact constructor, [FvDirect](meta/invert-flat.goal)
derives the rule index, the decoded signature entry and, given the
observed word store and memory views, the memoizing inference.
[FhDirect](meta/invert-twice.goal) then proves that the two reads
of an immediate cache hit give the same nonzero type, with typing
and membership in the resulting state. [FsDirect](meta/invert-backing.goal)
derives the bounds for that access before any write and connects
the result to a read from the backing buffer.
[FzFresh](meta/invert-fresh.goal) proves that a newly allocated primitive
starts with a zero cache word. Given a successful trace of the guards
and buffer operations, the call spends one unit, returns the selected
rule and writes it into the cache. Independent typing and semantic
membership follow without a reachability assumption on prior cache hits.
[FbFresh](meta/invert-slice-fresh.goal) derives the same result when
the arena and rule buffers are slices of a single word-addressed heap.
[CyPrimitive](meta/invert-c-primitive.goal) derives the inference,
typing and membership from successful execution of the projected
instructions for an emitted fixed primitive, including reused handles.
[DzObserved](meta/invert-d-observed.goal) covers a fresh handle or
an empty type slot. It constructs a finite decoder, identifies the
nonzero word returned by the call and proves its typing and membership
from the projected execution. It derives the output image from the
input history and uniform laws relating raw words to arena fields.
[DzComputed](meta/invert-d-computed.goal) constructs the call and an
immediate hit on the updated heap given the required bounds, disjoint
storage and field tests. It preserves the rule vector and types both
results with the constructed decoder.
[ExObserved](meta/invert-e-verified.goal) starts from the initialized
bucket array, a log of arena updates, a search or insertion and a
successful projected primitive call. It derives the bucket and link
invariants, the constructor result and agreement with the loader on
all initially live handles. [ExComputed](meta/invert-e-twice.goal)
builds both projected calls from the same constructor observations,
given the additional storage, budget and field conditions.
[FySound](meta/invert-f-sound.goal) constructs a decoder from the
arena history through the end of the command loop. It uses that
decoder to replay all eleven registrations and to interpret the
plain or certificate result. [GzSound](meta/invert-g-sound.goal)
lets each registration use the already installed rules during
synthesis. [HzSound](meta/invert-h-sound.goal) obtains the sort
observations at all eleven registrations from projected executions
of `sort_of` and the covered paths through `head`. This still requires
traces of the parser, synthesis and command operations.
[HzComputed](meta/invert-h-computed.goal) constructs a direct sort
return and an immediate cache hit. It types the original term and
proves membership at the level returned by both calls, given the
preceding inference and the input invariants.
[KzSound](meta/invert-k-sound.goal) proves declarative equality and
equality of interpretations for a separate projection of recursive
`head` calls. It covers memo hits, direct returns and LET misses.
It needs heap and allocation invariants and a successful projected
execution. [NzSound](meta/invert-n-sound.goal) adds APP misses where
the function returns a lambda. It requires a typing derivation for
the argument at the reached domain. [NzComputed](meta/invert-n-computed.goal)
constructs the execution tree for an identity application with
cached children and proves that its denotation belongs to that domain.
[OzComputed](meta/invert-o-computed.goal) specializes the argument
to `Prop` and the domain to `Type`. It derives the argument typing,
the application typing and equality with `Prop` from the corresponding
rows under the stated model and heap premises.
[QzSound](meta/invert-q-sound.goal) obtains the beta argument typing
from a nonempty type memo equal to the returned lambda's domain.
[SzSound](meta/invert-s-sound.goal) interprets trees of successful
`synth` calls consisting of type-cache hits and APP misses. It proves
reachability, inference, declarative typing and membership. It uses
the covered `head` paths, a contract for true returns from `equal`,
and representation assumptions on the heaps.
[TzSound](meta/invert-t-sound.goal) discharges that contract for
identical handles and for equal weak heads when comparison bypasses
the speculative loop.
[UzSound](meta/invert-u-sound.goal) extends the same result to
recursive comparison of distinct application heads. Each call
must still bypass speculation or finish on identical input handles.
[VzSound](meta/invert-v-sound.goal) adds the case where reducing
an application rebuilds it with the reduced function and original
argument. It covers the immediate non-APP exits from both spine
lookups under an explicit contract for the returned node.
[WzSound](meta/invert-w-sound.goal) derives the constructor contract
from a bucket observation, a scan or insertion and assumptions on
the returned heap and decoder.
[XzSound](meta/invert-x-sound.goal) includes speculative comparison
in those synthesis trees. When a child returns false the caller
may still succeed by reducing both applications in the updated heap.
Comparison that opens PI or LAM bodies remains outside this result.
[YzSound](meta/invert-y-sound.goal) covers both binder kinds when
the two openings with a shared fresh local return identical handles.
The domains can be distinct and require recursive comparison.
[ZzSound](meta/invert-z-sound.goal) obtains the fresh local from a
checked counter write and an observed LOCAL bucket search or insertion.
[ZaSound](meta/invert-za-sound.goal) derives the bound on old names
from a history of the arena. Both results still require representation
laws and a link from execution to the observed operations.
[ZbSound](meta/invert-zb-sound.goal) builds that history from
observations of the initialized vectors, memo edits, checked counter
writes and compact bucket operations.
[ZcSound](meta/invert-zc-sound.goal) derives the table invariant,
slot bounds and bucket operations from a history using one heap
slice and a projection of successful node calls.
[ZdSound](meta/invert-zd-sound.goal) constructs a single decoder for
the safe heaps and returns it with the judgments for the covered
application trees.
[ZeSound](meta/invert-ze-sound.goal) derives the binary allocation
contract from the node projection, row layout, syntax stability
and post-call heap safety.
[ZfSound](meta/invert-zf-sound.goal) derives syntax of cached types
from arena histories that record the constructor keys and writes
to the two memo columns. It still needs a history for each safe heap.
[ZgProjection](meta/invert-zg-projection.goal) derives the constructor
premise of `ZfSound` from a projected loop and explicit storage
witnesses. [ZgDecision](meta/invert-zg-decision.goal) proves that
a hit selects the first matching handle and a miss reaches zero.
[ZhNode](meta/invert-zh-node.goal) constructs one class of successful
calls from the budget and hash calculation, an empty bucket, spare
capacity and memory representation premises.
[ZiSound](meta/invert-zi-sound.goal) replaces the abstract constructor
in the application proof with checked bucket paths, buffer operations
and row writes. [ZjSound](meta/invert-zj-sound.goal) also computes
the loose bound and highest free identifier before publishing each
new row. Both results require a history of the safe heaps and a
synthesis tree for the covered calls.
[ZkSound](meta/invert-zk-sound.goal) defines the allowed heaps by
reachability from one initialized arena. It constructs the histories
and derives closure under the checked writes and node calls. The
representation of those heaps and the production call tree remain
open obligations.
[ZlSound](meta/invert-zl-sound.goal) threads the vector's base,
length and capacity through reservation and the eight pushes. It
proves that length stays within capacity at every reachable heap,
given an initial observation and preservation of these two fields
by ordinary stores. Connecting the observations to the C vector
remains open.
[ZmSound](meta/invert-zm-sound.goal) derives the initial observations
from the two projected reserves and fills, the matching array reads
and descriptor, and the starting value of the counter.
[ZnSound](meta/invert-zn-sound.goal) derives the reads and the
counter value from a sequence of projected word stores.
[ZoSound](meta/invert-zo-sound.goal) reads the descriptor from an
allocation history indexed by the largest bucket head. It derives
the descriptor at entry and its stability on ordinary writes.
[ZpSound](meta/invert-zp-sound.goal) derives the input heap for
synthesis from histories whose constructor paths include the chosen
allocation and operations. The history no longer needs the resulting
descriptor as a premise on every insertion.
[ZqSound](meta/invert-zq-sound.goal) uses these same paths inside
the synthesis tree. It derives the descriptor at each reached call,
including calls from replacement, head reduction and comparison.
[ZrSound](meta/invert-zr-sound.goal) uses a successful execution of
the projected metadata and push commands on a miss. It recovers
the values written into the row and the return observation.
[ZsSound](meta/invert-zs-sound.goal) derives the finite lookup
paths from the successful bucket loop in each constructor call.
[ZtSound](meta/invert-zt-sound.goal) also derives the capacity
choice and the space for the row from the projected reserve helper.
[ZuAppend](meta/invert-zu-append.goal) separately relates physical
and logical heaps through reservation and the eight pushes of a
fixed row, under explicit allocator and separation assumptions.
[ZvNode](meta/invert-zv-node.goal) relates a complete projected
constructor call on those heaps, preserving the result and remaining
budget. [ZvHistory](meta/invert-zv-history.goal) extends this to
reachable heaps, including counter increments and memo writes. The
guarded call in [ZwFollow](meta/invert-zw-follow.goal) also preserves
subsequent successful field reads through the returned handle.
[ZyOpen](meta/invert-zy-open.goal) and [ZyLambda](meta/invert-zy-lambda.goal)
transfer both modes of recursive replacement between these heaps.
[ZaaSound](meta/invert-zaa-sound.goal) uses the closing transfer to
prove typing and membership at the inferred type decoded on the
observed return heap, assuming the preceding body judgments and
the logical arena contracts.
[ZabSound](meta/invert-zab-sound.goal) derives unique local names
from a counter trace at entry and preserves them through closing.
[ZacSound](meta/invert-zac-sound.goal) derives that trace, heap
reachability and the constructor tag condition from a history of
guarded physical operations under the representation laws.
[ZadSound](meta/invert-zad-sound.goal) carries this history from
entry to the LAM arm through the final cache write. It relates the
term decoded at the original handle to the type decoded at the
returned handle, given the recursive call and body premises below.
[ZaeSound](meta/invert-zae-sound.goal) derives the opening path and
agreement of the closed type for every value of the local. The
recursive typing premise concerns only the opened body and its
inferred type, before closing.
[ZafSound](meta/invert-zaf-sound.goal) starts at the guard on a
lambda with an empty type memo. It derives domain closedness and
uses a judgment on the opened term and type under the local hypothesis.
[ZagSound](meta/invert-zag-sound.goal) separately verifies two
successive calls on a fresh local, including the first store and the
second hit. [ZahSound](meta/invert-zah-sound.goal) carries a memory
path through both calls under the local hypothesis and recovers
the judgment from the memo in the final heap.
[ZaiSound](meta/invert-zai-sound.goal) proves inference, declarative
typing and membership for a root with no local dependencies on the
projected lambda path. It uses [a cache invariant for nested
binders](#type-memos-under-nested-binders) that permits old local
entries to remain in memory after leaving their scope.
[ZajSound](meta/invert-zaj-sound.goal) constructs the domain table
from heap history and uses the declaration check on free locals.
It [links the local and lambda rules to physical reads and writes](#recovering-local-domains-from-the-heap).
[ZakRecursive](meta/invert-zak-recursive.goal) derives the initial
type cache and the two child judgments for [recursive synthesis of
sorts, locals and lambdas](#recursive-synthesis-of-sorts-locals-and-lambdas).
[ZalRecursive](meta/invert-zal-recursive.goal) adds [dependent products](#recursive-synthesis-of-dependent-products)
with the zero-codomain rule and both recursive calls.
[ZamRecursive](meta/invert-zam-recursive.goal) handles inferred types
that reduce to sorts by [contextual head reduction in binders](#contextual-head-reduction-in-binders).
[ZanSort](meta/invert-zan-sort.goal) supplies the contextual result
on a cache hit from a [head-cache history](#head-cache-history).
[ZapSound](meta/invert-zap-sound.goal) builds the [cache history
from projected execution](#cache-history-from-projected-execution)
and proves the sort judgment across successive calls.
[ZaqRecursive](meta/invert-zaq-recursive.goal) derives this
[history during recursive synthesis](#head-history-during-recursive-synthesis)
and uses the sort judgments in both binder rules.
[ZarRecursive](meta/invert-zar-recursive.goal) derives
[constructor edits on the physical heap](#constructor-edits-on-the-physical-heap)
and uses one heap invariant for the two caches.
[ZasRecursive](meta/invert-zas-recursive.goal) derives
[type-cache preservation during sort reads](#type-cache-preservation-during-sort-reads)
from the head calls and the following constructors.
[ZatRecursive](meta/invert-zat-recursive.goal) establishes the
[syntax of returned rows](#syntax-of-returned-rows) at the type save.
[ZauRecursive](meta/invert-zau-recursive.goal) derives
[binder visibility through recursive calls](#binder-visibility-through-recursive-calls)
for the same write.
[ZavRecursive](meta/invert-zav-recursive.goal) derives
[operand visibility and the lambda exit guard](#operand-visibility-and-the-lambda-exit-guard).
[ZawRecursive](meta/invert-zaw-recursive.goal) uses a separate heap
theorem to [derive the sort inputs from synthesis](#deriving-the-sort-inputs-from-synthesis).
[ZaxRecursive](meta/invert-zax-recursive.goal) uses the head reduction
and the opening traversal to [derive the replacement guards](#deriving-the-replacement-guards).
[ZayRecursive](meta/invert-zay-recursive.goal) uses the successful
call to [derive the exit history](#deriving-the-exit-history).
[ZazRecursive](meta/invert-zaz-recursive.goal) derives the
[entry history for a constructor tree](#deriving-the-entry-history-from-constructor-calls).
[ZbaFirst](meta/invert-zba-first.goal) preserves rule handles across
[primitive checks and the next parse](#primitive-sequences-and-the-next-parse).
[ZbbFirst](meta/invert-zbb-first.goal) follows [synthesis with an installed rule table](#synthesis-with-an-installed-rule-table).
[ZbcFirst](meta/invert-zbc-first.goal) derives this result from
[the eleven projected registrations](#the-eleven-registrations-and-the-next-synthesis).
[ZbdFirst](meta/invert-zbd-first.goal) supplies the [reader projection](#from-reader-calls-to-the-allocation-trace).
[ZbeFirst](meta/invert-zbe-first.goal) proves [absence of free locals](#free-locals-in-the-first-declaration)
for the type and body after the two parses, synthesis and the sort read.
[ZbfFirst](meta/invert-zbf-first.goal) follows body synthesis, comparison and
[sealing of the first theorem](#sealing-the-first-theorem).
[ZbgFirst](meta/invert-zbg-first.goal) follows that handle through
[registration and lookup](#reading-back-a-sealed-theorem).
[ZbhFirst](meta/invert-zbh-first.goal) links the sealing heap to
[the next request's type parse](#parsing-a-request-with-one-global).
[ZbiFirst](meta/invert-zbi-first.goal) follows [the next request](#checking-the-next-request)
through the level-zero sort probe and a restricted positive comparison.
[ZbjFirst](meta/invert-zbj-first.goal) identifies [the type returned
on a cache hit](#the-sealed-type-cache) under a guarded history.
[ZbkFirst](meta/invert-zbk-first.goal) [derives that history](#deriving-the-write-history)
from the projected operations and proves the tag used by dispatch.
[ZblFirst](meta/invert-zbl-first.goal) extends the query to
[recursive references to the sealed value](#recursive-references-in-a-query).
[ZbmFirst](meta/invert-zbm-first.goal) includes [natural number synthesis](#natural-number-synthesis)
in recursive queries. [ZbnPhysical](meta/invert-zbn-physical.goal)
proves [semantic typing on a recursor cache miss](#decoding-the-recursor-type)
for the projected dispatcher. [ZboPhysical](meta/invert-zbo-physical.goal)
extends this result to [later type cache hits](#rereading-a-recursor-type).
[ZbpChecked](meta/invert-zbp-checked.goal) proves the result for
either cache branch on the [first parsed term after registration](#tracking-recursor-writes-through-registration).
[ZbqChecked](meta/invert-zbq-checked.goal) derives [typing for both named recursors](#typing-the-named-recursors)
in the small and joint signatures.
[ZbrChecked](meta/invert-zbr-checked.goal) derives the recursor fields
from [the input token](#reading-the-two-recursor-names).
[ZbsChecked](meta/invert-zbs-checked.goal) covers a
[first definition with a recursor body](#a-first-definition-with-a-recursor-body).
[ZbtBody](meta/invert-zbt-body.goal) proves [conversion to the declared type](#comparing-the-declared-and-inferred-types)
for identical inputs or identical head results under additional
history and interpretation premises.
[ZbuBody and ZbvBody](#deriving-the-head-history-and-recursive-calls)
derive the history and the calls that need evidence.
[ZbwBody](meta/invert-zbw-body.goal) derives the
[shapes of the relevant rows](#deriving-the-shape-of-a-head-reduction)
from the layout and two code equations.
[ZbxBody and ZbyBody](#deriving-substitution-and-the-let-bounds)
derive substitution and the two let bounds from the projected operations.
[ZbzBody, ZcaBody and ZcbBody](#typing-the-argument-of-a-beta-call)
derive the beta guards, type both recursor products and reuse the
inferred type for matching beta arguments.
[ZccBody](#recovering-the-argument-match-from-heap-reads) derives
the product match from the inferred handle and the domain row.
[ZcdBody](#excluding-free-locals-from-both-operands) proves that
both comparison operands are free of local variables.
[ZceBody](#identifying-the-recursor-in-the-body) recovers the token
and its universe from the parsed result. [ZcfBody](#constructing-the-syntax-trees)
constructs the trees used by the proof and derives their stability
and the interpretation of local variables.
[ZcgBody](#proving-the-row-equations-at-the-chosen-depth) derives
the row equations for those trees on both heaps.
[ZchBody](#deriving-the-tree-layout-from-the-key) obtains the tree
shape from those equations. [ZciBody](#excluding-sentinel-children)
derives child visibility from the checks in the constructor.
[ZcjAppend](#metadata-of-an-inserted-row) proves the two stored
bounds of a newly inserted row from the bounds of its children.
[ZckBody](#preserving-the-bounds-of-all-syntax-rows) derives the
bounds from the history of the logical heap.
[Finite indices](#finite-bound-indices) suffice for the recursor.
[ZcmBody](#agreement-between-trees-and-decoded-terms) derives
quotation for the selected tree and decoder.
[ZcnBody](#compact-and-archive-keys) supplies the compact key projections.
[ZcoSound](#reading-a-successful-comparison-from-memory) derives
declarative and semantic equality for a successful stored archive
comparison under the reachability and representation hypotheses.
[ZcpReach](#comparison-status-across-archive-updates) derives cache
reachability and the status invariant from an operation history.
[ZcqSound](#archive-comparison-on-a-flat-vector) uses the individual
word assignments and the raw reads on a flat archive vector.
[ZcrSound](#comparison-updates-in-the-backing-heap) derives that
result using a functional update to the backing heap.
[ZcsNew](#fresh-comparisons-before-the-success-write) derives
equality from a branch tree before storing success.
[ZctSound](#nested-calls-to-archive-equality) covers the three
projected successes of `equal`, including nested cache updates.
[ZcuStandalone and ZcuJoint](#archive-body-checks-and-joint-replay)
use these comparisons in the final declaration walk.
[ZcvInfer](#observing-the-inferred-type-at-offset-seven) derives
the top-level inference judgment from an observation of the type
slot and a sequence of justified updates.
[ZdcZero](#zero-returns-from-the-arithmetic-evaluator) derives the
ordered operand calls on a zero return from evaluation.
[ZddSound](#opening-a-lambda-in-the-archive-head-function) follows
the lambda branch through the common store. For two early returns
from substitution, [ZdeSound](#early-returns-from-opening-an-archive-term)
derives the opening from input representation and the projected guards.
[ZdfEarly](#checking-the-argument-up-to-conversion) allows the argument
check to use a convertible domain when proving the result of this call.
[ZdgEarly](#reusing-a-head-result-after-argument-conversion) proves
that the write preserves the cache invariant for declarative typing
and equality, and that the next guarded load returns an equal term.
[ZdhEarly](#checking-a-cached-type-against-a-domain) derives the
argument check and preservation on a path with cached inference.
[ZdiJoint](#checking-the-body-of-an-archive-declaration) uses the
liveness of the declared type derived from the sort check and the
guarded comparison in each body check.
[ZdjSound](#finding-the-comparison-row) derives the comparison
key, declared type liveness and typing for a cached check from the
bucket and link histories, a search trace and a positive status.
[ZdkSound](#publishing-a-bucket-and-its-collision-link) derives the
two histories from one trace of allocations and memo writes.
[ZdlSound](#bounding-stamps-across-archive-resets) derives stamp
separation across resets. [ZdmSound](#preserving-links-across-four-memo-columns)
combines resets, publication and writes to all four memo columns.
[ZdnJoint](#bounding-resets-by-the-declaration-vector) derives the
generation bound for the cached declaration body comparison from
the projected loops and the range of the final declaration vector.
[ZdoFamily](#reading-back-the-family-group) identifies the group
read by the checker. [ZdpJoint](#preserving-imported-groups-through-joint-replay)
shows that joint additions preserve the imported group IDs.
Connecting the synthesis tree to a production run remains open.
[LzSound](meta/invert-l-sound.goal) covers the last two calls in
lambda synthesis. Given the earlier domain and body judgments and
the arena invariants, it proves typing and membership at the type
decoded from the returned handle. [LzUndo](meta/invert-l-undo.goal)
shows that reopening the closed type with the same local recovers
the original syntax tree.
[MzSound](meta/invert-m-sound.goal) starts before opening the lambda
body. It proves that changing the fresh local's value leaves the
closed type unchanged. It still needs a typing derivation for the
recursive call under that local and a representation of the heaps.
[MzComputed](meta/invert-m-computed.goal) constructs the local
derivation for the identity lambda and identifies its type as
`KPi A A`, given the domain, heap, decoder and constructor premises.
[CyHit](meta/invert-c-hit.goal) handles a nonempty
cache on any live syntax row with the cache invariant.
Both readers reconstruct name tables from traces of writes and
lookups in a flat vector. The joint proof relates the translator's
vector writes to one walk of the final declaration graph. The missing
implication is from successful production execution on the original
bytes to traces satisfying the representation and checking assumptions.

## Replay

To check all derivations and required conclusions once, run this from
the repository root with a C11 compiler available. Choose an unused
output path.

```sh
PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh metatheory-book proof.hol
```

This rebuilds the checker and projections, assembles the book from
source and writes the checked input after acceptance. Its format is
the derivations, one NUL byte and the independent conclusions. A
standalone build of [meta.mkt](meta.mkt) can read it on standard
input with a 32 MiB stack. A standalone replay needs a trusted copy
of the intended conclusions and the projected definitions. Checking
an arbitrary book does not identify it with a source revision.

For unit tests, refusal controls and separate dependent replay, run

```sh
PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh metatheory
SANITIZE=1 PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh metatheory
PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh dependent
SANITIZE=1 PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh dependent
```

[The driver](../../examples/learn-reciprocity/check.sh) uses a Makoto
seed or builds one from the pinned snapshot. [The tests](../../examples/learn-reciprocity/meta-test.sh)
translate selected source and the generated `dependent.c`, combine the
derivations in dependency order and supply a separate sequence of
required conclusions. Replay first checks the original abstract keys.
The exported book rechecks those derivations with a format-specific
key type and defined comparison fields before applying the specialized
theorems. Neither build treats the previous verdict as a proof.
The driver uses the same translation unit for
the executable and all nine C readers. No theorem
archive, Lean toolchain, learner, network, package profile or Ofuda is
involved. `check.sh native` separately checks the number theory library
with the production checker. A pass there does not discharge a soundness
obligation. With the pinned export at
`target/reciprocity/exports/norm.ndjson`, run the joint replay separately.

```sh
PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh native
```

### Verification record

Normal replay and replay under AddressSanitizer and UndefinedBehaviorSanitizer
each checked 5,626 theorems and 4,436 required conclusions on identical
inputs. The count includes both forms of [NoReplay](meta/reader-plain.goal),
one using `NoRun` and one spelling out its operations. Each extension
replayed all the derivations and goals.
The checker compares arguments of applications with a common
function before reducing the function. The current term table
has 4,194,301 buckets. Each probe still spends one unit of work.

| Through | Theorems | Required conclusions | New refusals |
| --- | ---: | ---: | ---: |
| Kernel entry | 1,863 | 949 | 357 |
| Joint arena | 1,900 | 986 | 19 |
| Name installation and lookup | 2,003 | 1,081 | 68 |
| Physical histories and bounds | 2,031 | 1,107 | 14 |
| Contents and lengths in one trace | 2,051 | 1,127 | 12 |
| Stability across balanced calls | 2,056 | 1,132 | 4 |
| Recursive vector parser | 2,097 | 1,173 | 23 |
| Declaration and request reads | 2,110 | 1,186 | 11 |
| Joint reader loop | 2,118 | 1,194 | 11 |
| Finite vector writes and compact requests | 2,134 | 1,210 | 12 |
| Plain loop and consistency | 2,148 | 1,216 | 8 |
| Certificate loop and entry | 2,158 | 1,223 | 12 |
| Generated entry and input operations | 2,189 | 1,250 | 56 |
| Construction of successful entry traces | 2,202 | 1,263 | 7 |
| Additional entry macro checks | — | — | 2 |
| Numeric dispatch, marker array and trivia loops | 2,244 | 1,289 | 61 |
| Arena initialization and primitive allocation traces | 2,261 | 1,303 | 35 |
| Primitive registrations and lookup guards | 2,279 | 1,316 | 70 |
| Rule coverage and host callback | 2,293 | 1,321 | 16 |
| Canonical rows and independent spelling | 2,303 | 1,329 | 11 |
| Lookup during registration | 2,310 | 1,334 | 5 |
| Parse rules, spellings and scope | 2,542 | 1,448 | 25 |
| Fixed atoms, applications and binders | 2,645 | 1,495 | 15 |
| Grammar agreement and primitive lookup | 2,657 | 1,507 | 12 |
| Decoded handles, node construction and memoizing inference | 2,708 | 1,536 | 17 |
| Flat data vector and type-pointer write | 2,724 | 1,548 | 12 |
| Generated primitive return and store offset | 2,724 | 1,548 | 19 |
| Early type-cache return | 2,730 | 1,554 | 6 |
| Immediate reuse after a primitive store | 2,736 | 1,560 | 5 |
| Generated cache test and reload | 2,736 | 1,560 | 5 |
| Checked addition and backing storage | 2,743 | 1,567 | 14 |
| Entry guards, budget and physical assignment | 2,760 | 1,583 | 18 |
| Primitive cache hit and store | 2,771 | 1,594 | 10 |
| Dispatch and freshly allocated primitives | 2,782 | 1,605 | 10 |
| Arena and rule buffers in one heap | 2,793 | 1,616 | 12 |
| Instruction semantics and arithmetic | 2,826 | 1,643 | 12 |
| Instructions projected from the primitive branch | 2,844 | 1,661 | 24 |
| Construction of two consecutive calls | 2,858 | 1,675 | 10 |
| Reused handles and reachable cache hits | 2,867 | 1,684 | 10 |
| Both results and the post-store frame | 2,871 | 1,688 | 5 |
| Finite decoder existence and uniqueness | 2,900 | 1,713 | 13 |
| Reading eight-word rows and updating the heap | 2,910 | 1,723 | 10 |
| Deriving the image of a successful primitive exit | 2,922 | 1,735 | 9 |
| Typing with the derived image | 2,925 | 1,738 | 5 |
| Initial zero key and transfer to a constructed decoder | 2,932 | 1,745 | 7 |
| Two executions with the constructed decoder | 2,933 | 1,746 | 4 |
| Inverting a successful call with an empty type slot | 2,937 | 1,750 | 6 |
| Independent typing and membership conclusion changes | — | — | 2 |
| Reservation and eight consecutive pushes | 2,948 | 1,761 | 11 |
| Projected node comparisons, stores and arena growth | 2,958 | 1,771 | 27 |
| Replaying the arena history with a constructed decoder | 2,968 | 1,781 | 11 |
| Primitive inference after recorded allocation | 2,973 | 1,786 | 12 |
| Short-circuit search and bucket updates through registration | 2,981 | 1,794 | 10 |
| Bucket history through the primitive calls | 2,986 | 1,799 | 8 |
| Deriving the initial row and empty memos | 2,994 | 1,807 | 10 |
| Carrying arena and bucket invariants across a segment | 3,001 | 1,814 | 10 |
| Registration order, rule stores and propagation of decoder equations | 3,010 | 1,820 | 9 |
| Head memo reads and separation from other cells | 3,020 | 1,830 | 11 |
| Synthesis result, head hit and self-return store | 3,029 | 1,839 | 12 |
| Replaying all eleven registrations with one decoder | 3,035 | 1,845 | 13 |
| Registered primitive inference and immediate reuse | 3,037 | 1,847 | 6 |
| Final decoder and both command modes | 3,041 | 1,851 | 8 |
| Changes to the required primitive and command results | — | — | 4 |
| Access to the incoming rule vector during synthesis | 3,047 | 1,857 | 8 |
| Carrying that prefix through the main callback | 3,050 | 1,860 | 5 |
| Head guard, memo test, store and sort inspection | 3,060 | 1,870 | 13 |
| Projecting the generated head and sort operations | 3,064 | 1,874 | 54 |
| From successful sort execution to the head observation | 3,067 | 1,877 | 10 |
| Sort executions at all eleven registrations | 3,070 | 1,880 | 7 |
| Constructing individual head and sort operations | 3,076 | 1,886 | 12 |
| Direct sort return, immediate reuse and decoded reduction | 3,081 | 1,891 | 11 |
| Typing and membership at the returned level | 3,086 | 1,896 | 10 |
| Changes to the required payload, mode results, typing and membership | — | — | 5 |
| LET reduction and publication of a memo | 3,090 | 1,900 | 10 |
| Row reads and the single memo edit | 3,095 | 1,905 | 11 |
| Projected LET and opening operations | 3,097 | 1,907 | 46 |
| Traversal, declarative opening and semantic interpretation | 3,102 | 1,912 | 10 |
| Moving the input and writing the recursive result | 3,112 | 1,922 | 19 |
| Induction on head calls | 3,118 | 1,928 | 18 |
| Projected replacement, quotation and heap preservation | 3,139 | 1,949 | 75 |
| Induction on replacement calls and matching-index execution | 3,145 | 1,955 | 23 |
| Changes to the opening, reachability and equality conclusions | — | — | 6 |
| Projecting the closing branch and lambda tail | 3,157 | 1,967 | 52 |
| Closing a type, typing the lambda and reopening the type | 3,174 | 1,984 | 26 |
| Changes to lambda typing, membership and reopened syntax | — | — | 3 |
| Quotation under changes to one local, opening and local typing | 3,187 | 1,997 | 21 |
| From opening the lambda body to the returned PI handle | 3,191 | 2,001 | 22 |
| Changes to the quoted tree, lambda body and returned type | — | — | 3 |
| Identity lambda from bound zero to the decoded product | 3,197 | 2,007 | 20 |
| Changes to the result handle, identity body and codomain | — | — | 3 |
| Projecting the beta arm, decoding its rows and opening the body | 3,207 | 2,017 | 52 |
| Cache miss, function call and lambda inspection | 3,214 | 2,024 | 16 |
| Carrying the argument through both recursive calls | 3,220 | 2,030 | 16 |
| Induction over mixed beta, LET, hit and direct calls | 3,225 | 2,035 | 22 |
| Changes to the typing premise and the two equality judgments | — | — | 3 |
| Constructing hits, APP dispatch and opening bound zero | 3,232 | 2,042 | 23 |
| Identity application, final memo and original argument | 3,238 | 2,048 | 24 |
| Changes to the returned handle, memo value and membership | — | — | 3 |
| Reading a live sort and typing its universe successor | 3,242 | 2,052 | 13 |
| Sorts zero and one, application and closed codomain opening | 3,245 | 2,055 | 16 |
| Identity lambda inference and discharging the argument judgment | 3,252 | 2,062 | 16 |
| Typing and evaluating the identity applied to Prop | 3,254 | 2,064 | 16 |
| Changes to the inferred universe, result and membership | — | — | 3 |
| Reading the argument type in the heap returned by the function | 3,259 | 2,069 | 22 |
| Induction over head calls with observed argument memos | 3,262 | 2,072 | 12 |
| Changes to the memo slot, domain field and result | — | — | 3 |
| APP dispatch, calls, product fields, comparison and type write | 3,269 | 2,079 | 70 |
| Complete APP trace and general small application rule | 3,271 | 2,081 | 10 |
| Changes to the trace and comparison conclusion | — | — | 4 |
| Recursive results, PI children and type publication | 3,277 | 2,087 | 19 |
| Transport through opening and the physical write at offset six | 3,282 | 2,092 | 18 |
| Application inference, memo hits and dispatch order | 3,289 | 2,099 | 26 |
| Induction over nested synthesis and head calls | 3,294 | 2,104 | 19 |
| Changes to the budgets, comparison contract and judgments | — | — | 6 |
| Comparison guard, direct equality and equal weak heads | 3,305 | 2,115 | 66 |
| Exhaustion, direct success and synthesis with projected equality | 3,308 | 2,118 | 10 |
| Changes to comparison order, fuel, typing and membership | — | — | 6 |
| Structural comparison through the APP return | 3,314 | 2,124 | 61 |
| Decoding both APP rows across a recursive comparison | 3,323 | 2,133 | 30 |
| Comparison induction and synthesis with APP congruence | 3,330 | 2,140 | 23 |
| Changes to the returned heap, arguments, tags and judgments | — | — | 7 |
| Neutral APP projection through the head store | 3,336 | 2,146 | 56 |
| Neutral reduction, returned key and synthesis | 3,344 | 2,154 | 26 |
| Changes to the neutral execution and judgments | — | — | 6 |
| APP bucket lookup, insertion and the constructor contract | 3,349 | 2,159 | 20 |
| Changes to liveness, bucket pointers, key order and judgments | — | — | 6 |
| Speculative comparison reader, scan and checked arithmetic | 3,358 | 2,168 | 85 |
| Paired traversal, both comparison outcomes and recursive calls | 3,389 | 2,199 | 96 |
| Fallback, comparison induction and application synthesis | 3,394 | 2,204 | 15 |
| Changes to the loop result, state, call order and judgments | — | — | 8 |
| Fresh local, paired opening and direct comparison of bodies | 3,405 | 2,215 | 30 |
| Binder comparison and synthesis with convertible domains | 3,413 | 2,223 | 24 |
| Changes to freshness, body reads, the local and judgments | — | — | 7 |
| Fresh counter projection, checked store and LOCAL allocation | 3,429 | 2,239 | 70 |
| Changes to the serial, counter evidence, operands and judgments | — | — | 8 |
| Occurrence paths, arena histories and counter invariant | 3,448 | 2,258 | 39 |
| Changes to the history rules, bound and judgments | — | — | 7 |
| Physical initialization, edits, increments and bucket operations | 3,462 | 2,272 | 39 |
| Changes to physical fields, operation order and judgments | — | — | 7 |
| Bucket selection, publication and the table across calls | 3,485 | 2,295 | 78 |
| Changes to arithmetic, cost, heap and decoding conclusions | — | — | 8 |
| A common decoder for bounded arenas and application synthesis | 3,509 | 2,319 | 46 |
| Changes to decoder depth, word capacity, heap and judgments | — | — | 8 |
| Binary allocation from field comparisons and the final layout | 3,520 | 2,330 | 36 |
| Changes to constructor cases, raw fields, heap and judgments | — | — | 7 |
| Live syntax targets for type-cache hits | 3,548 | 2,358 | 76 |
| Changes to cache columns, key classification, addresses and judgments | — | — | 10 |
| Bucket traversal, reservation and insertion | 3,585 | 2,395 | 84 |
| Changes to traversal, write order, capacity, exit and call conclusions | — | — | 14 |
| Constructing the eight writes and an insertion into an empty bucket | 3,598 | 2,408 | 41 |
| Changes to store addresses, the bucket link, exit and call conclusions | — | — | 11 |
| Forward scans, relocated buffers and a common constructor | 3,633 | 2,443 | 57 |
| Changes to copy order, reservation, layout, history and typing conclusions | — | — | 22 |
| Metadata evaluation and publication, including 12 reader refusals | 3,649 | 2,459 | 48 |
| Changes to field reads, arithmetic, publication and semantic conclusions | — | — | 12 |
| Initialization and reachable heaps for synthesis | 3,671 | 2,481 | 48 |
| Changes to histories, heap effects, initialization and typing conclusions | — | — | 19 |
| Vector capacity across allocation, cache writes and counter updates | 3,690 | 2,500 | 52 |
| Changes to address, length, execution and membership conclusions | — | — | 19 |
| Deriving the initial vector state from the two fills | 3,696 | 2,506 | 15 |
| Changes to initial capacities, reads, pointer progression and typing | — | — | 6 |
| Counter, reservations and stores, including 12 generated C controls | 3,709 | 2,519 | 49 |
| Changes to the write histories, separation, lengths and membership | — | — | 13 |
| Maximum bucket head and allocation history | 3,726 | 2,536 | 39 |
| Changes to the maximum, field reads, memo effects and typing | — | — | 17 |
| Replaying constructor paths before synthesis | 3,744 | 2,554 | 46 |
| Changes to allocation, publication, histories and membership | — | — | 18 |
| Constructor paths inside synthesis | 3,750 | 2,560 | 25 |
| Changes to history, capacity, call projection and membership | — | — | 6 |
| Metadata and pushes on one relocated buffer | 3,763 | 2,573 | 49 |
| Changes to tag decisions, fields, publication, history and membership | — | — | 13 |
| Bucket loop and slot reservation, including 14 generated C cases | 3,800 | 2,610 | 91 |
| Changes to probe paths, size choice, constructor results and membership | — | — | 37 |
| Allocator observations, logical copy and eight pushes | 3,813 | 2,623 | 36 |
| Changes to the frame, buffers, stores and final heap | — | — | 13 |
| Physical constructor execution and histories on two heaps | 3,865 | 2,675 | 70 |
| Changes to read results, replay, allocation, guards and histories | — | — | 52 |
| Guarded calls and subsequent reads through the returned handle | 3,869 | 2,679 | 10 |
| Changes to the descriptor, read result, guard and returned handle | — | — | 4 |
| Recursive replacement, opening and the final lambda calls | 3,885 | 2,695 | 40 |
| Changes to child calls, guarded reads, budgets and PI operands | — | — | 16 |
| Lambda typing and membership on observed heaps | 3,890 | 2,700 | 14 |
| Changes to the domain, result state, field address and membership | — | — | 5 |
| Local serials, fresh issuance and preservation during closing | 3,901 | 2,711 | 22 |
| Changes to serials, row identity, constructor guards and typing | — | — | 11 |
| Fresh calls, memo writes and physical histories of local names | 3,930 | 2,740 | 80 |
| Changes to counter reads, inserted fields, traces and judgments | — | — | 29 |
| Lambda operands, recursive calls, closing and the type cache | 3,962 | 2,772 | 85 |
| Changes to the call sequence, heap, slot and typing conclusions | — | — | 32 |
| Lambda sort, fresh local, opening and agreement after closing | 3,980 | 2,790 | 61 |
| Changes to the bound, heap transfers and valuation judgments | — | — | 18 |
| Universal elimination across two groups of arguments | — | — | 8 |
| Lambda entry, quotation under a local and scoped type memos | 4,011 | 2,821 | 121 |
| Changes to entry fields, local scope, return paths and conclusions | — | — | 31 |
| First local inference, older source writes and a repeated lookup | 4,015 | 2,825 | 20 |
| Changes to the four local memo conclusions | — | — | 4 |
| Memory history, the guarded store and the conditional type lookup | 4,024 | 2,834 | 30 |
| Changes to memory rules and removal of the local hypothesis | — | — | 9 |
| Nested binders, local calls and the projected lambda return | 4,055 | 2,865 | 105 |
| Changes to local dependencies, heap order, typing and membership | — | — | 31 |
| Derivation of local domains, the free count and the guarded type store | 4,089 | 2,899 | 108 |
| Changes to the history, physical columns and required judgments | — | — | 34 |
| Recursive synthesis of sorts, locals and lambdas | 4,127 | 2,937 | 100 |
| Changes to induction, heaps, branch selection and the required judgments | — | — | 38 |
| Recursive synthesis of dependent products | 4,149 | 2,959 | 59 |
| Changes to the product, branch, cache and membership conclusions | — | — | 22 |
| Adjacent lambda reductions | — | — | 9 |
| Generated product branch and level selection | — | — | 26 |
| Contextual head reduction in both binder paths | 4,178 | 2,988 | 84 |
| Changes to reduction, heap and typing conclusions | — | — | 29 |
| Head-cache reads and recorded calls | 4,191 | 3,001 | 56 |
| Changes to cache, history and sort judgments | — | — | 17 |
| Changes to the definitions of sort evidence, hit traces and recorded calls | — | — | 4 |
| Constructing the publication history in recursive calls | 4,214 | 3,024 | 106 |
| Changes to the guard, publication and reduction conclusions | — | — | 26 |
| Successive calls and prior producers | 4,220 | 3,030 | 33 |
| Changes to the prior path, producer and sort conclusions | — | — | 11 |
| Changes to the projected execution and history definitions | — | — | 8 |
| Head history during recursive synthesis | 4,239 | 3,049 | 138 |
| Changes to the path, typing and membership conclusions | — | — | 37 |
| Changes to the synthesis and store definitions | — | — | 10 |
| Constructor edits and both caches on physical heaps | 4,274 | 3,084 | 213 |
| Changes to the physical history and typing conclusions | — | — | 59 |
| Changes to the constructor and traversal definitions | — | — | 13 |
| Type-cache preparation through sort reads | 4,299 | 3,109 | 167 |
| Changes to the preparation and typing conclusions | — | — | 65 |
| Changes to the head, sort and branch definitions | — | — | 10 |
| Syntax at constructor returns | 4,309 | 3,119 | 76 |
| Changes to the row and synthesis conclusions | — | — | 26 |
| Changes to the return and branch definitions | — | — | 6 |
| Heap growth through recursive synthesis | 4,321 | 3,131 | 100 |
| Changes to the prefix and synthesis conclusions | — | — | 32 |
| Changes to the growth and branch definitions | — | — | 7 |
| Operand visibility and the lambda exit guard | 4,342 | 3,152 | 134 |
| Changes to the operand and synthesis conclusions | — | — | 51 |
| Changes to the read, opening and branch definitions | — | — | 14 |
| Synthesis and sort inputs | 4,378 | 3,188 | 250 |
| Changes to the heap and synthesis conclusions | — | — | 112 |
| Changes to the cache, call and site definitions | — | — | 34 |
| LET and beta replacement guards | 4,384 | 3,194 | 32 |
| Changes to the replacement and typing conclusions | — | — | 18 |
| Changes to the head callbacks and dispatch | — | — | 6 |
| Closure of the allocation history | 4,405 | 3,215 | 81 |
| Changes to the history and typing conclusions | — | — | 36 |
| Changes to the tags and history definitions | — | — | 9 |
| Constructor trees and entry history | 4,436 | 3,246 | 137 |
| Changes to the parser and typing conclusions | — | — | 69 |
| Changes to the constructor and history definitions | — | — | 35 |
| Primitive sequences and the next parse | 4,445 | 3,255 | 51 |
| Changes to the sequence and lookup conclusions | — | — | 25 |
| Changes to the telescope and sequence definitions | — | — | 13 |
| Synthesis with an installed rule table | 4,472 | 3,282 | 147 |
| Changes to the branch and history conclusions | — | — | 64 |
| Changes to the recursive synthesis definitions | — | — | 56 |
| The eleven registrations and the next synthesis | 4,485 | 3,295 | 51 |
| Changes to the vector and startup conclusions | — | — | 25 |
| Changes to the vector and batch definitions | — | — | 20 |
| From reader calls to the allocation trace | 4,504 | 3,314 | 86 |
| Changes to the reader conclusions | — | — | 36 |
| Changes to the reader definitions | — | — | 25 |
| Free locals in the first declaration | 4,523 | 3,333 | 134 |
| Changes to the closure conclusions | — | — | 65 |
| Changes to the closure definitions | — | — | 24 |
| Sealing the first theorem | 4,534 | 3,344 | 91 |
| Changes to the sealing conclusions | — | — | 47 |
| Changes to the sealing definitions | — | — | 19 |
| Registering and looking up the first theorem | 4,560 | 3,370 | 148 |
| Changes to the name lookup conclusions | — | — | 76 |
| Changes to the name lookup definitions | — | — | 28 |
| Parsing the next requested type with one global | 4,582 | 3,392 | 118 |
| Changes to the global lookup conclusions | — | — | 53 |
| Changes to the global lookup definitions | — | — | 20 |
| Query synthesis, sealed payload and comparison | 4,592 | 3,402 | 99 |
| Changes to the query conclusions | — | — | 53 |
| Sealed cache, physical writes and comparison | 4,624 | 3,434 | 170 |
| Changes to sealed cache conclusions | — | — | 77 |
| Changes to sealed cache definitions | — | — | 20 |
| From rule registration through sealed dispatch | 4,656 | 3,466 | 223 |
| Changes to write history conclusions | — | — | 92 |
| Changes to write history definitions | — | — | 15 |
| Recursive sealed reads during query synthesis | 4,671 | 3,481 | 124 |
| Changes to recursive query conclusions | — | — | 50 |
| Changes to the recursive dispatcher | — | — | 3 |
| Natural number cases in recursive synthesis | 4,696 | 3,506 | 158 |
| Changes to natural number conclusions | — | — | 59 |
| Changes to the constructor graph and dispatcher | — | — | 57 |
| Recursor reader and source changes | — | — | 15 |
| Decoding and recursor membership | 4,721 | 3,531 | 177 |
| Changes to decoder and typing conclusions | — | — | 73 |
| Changes to decoder definitions | — | — | 17 |
| Returning the stored recursor type | 4,734 | 3,544 | 87 |
| Changes to recursor hit conclusions | — | — | 44 |
| Changes to the history and hit definitions | — | — | 14 |
| Tracking recursor writes through registration | 4,765 | 3,575 | 264 |
| Changes to last write conclusions | — | — | 112 |
| Changes to the pointer index and branch definitions | — | — | 24 |
| Named recursors in both signatures | 4,800 | 3,610 | 122 |
| Changes to the named recursor conclusions | — | — | 80 |
| Reading the two recursor names | 4,828 | 3,638 | 200 |
| Changes to the input token conclusions | — | — | 82 |
| Changes to the token and parse definitions | — | — | 5 |
| First definition with a recursor body | 4,838 | 3,648 | 113 |
| Changes to the definition body conclusions | — | — | 57 |
| Comparison with the declared type | 4,849 | 3,659 | 114 |
| Changes to comparison and declared-type conclusions | — | — | 54 |
| Deriving the head cache history | 4,865 | 3,675 | 104 |
| Changes to history conclusions | — | — | 49 |
| Changes to history definitions | — | — | 19 |
| Deriving the recursive calls | 4,875 | 3,685 | 97 |
| Changes to call set conclusions | — | — | 41 |
| Changes to call set definitions | — | — | 32 |
| Reading let and beta rows | 4,884 | 3,694 | 83 |
| Changes to row conclusions | — | — | 42 |
| Changes to row definitions | — | — | 22 |
| Opening the body by replacement | 4,892 | 3,702 | 93 |
| Changes to replacement conclusions | — | — | 45 |
| Changes to replacement definitions | — | — | 22 |
| Deriving the let bounds | 4,900 | 3,710 | 95 |
| Changes to opening guard conclusions | — | — | 46 |
| Changes to opening guard definitions | — | — | 16 |
| Typing the guarded application | 4,913 | 3,723 | 149 |
| Changes to application conclusions | — | — | 66 |
| Changes to application definitions | — | — | 18 |
| Forming both recursor products | 4,963 | 3,773 | 205 |
| Changes to product conclusions | — | — | 106 |
| Changes to product definitions | — | — | 17 |
| Matching the inferred type | 4,967 | 3,777 | 37 |
| Changes to match conclusions | — | — | 21 |
| Changes to the match definition | — | — | 8 |
| Reading the argument and domain | 4,986 | 3,796 | 193 |
| Changes to heap observation conclusions | — | — | 80 |
| Changes to heap observation definitions | — | — | 25 |
| Excluding free locals from both operands | 4,995 | 3,805 | 104 |
| Changes to closure conclusions | — | — | 36 |
| Changes to the construction invariant | — | — | 5 |
| Identifying the recursor in the body | 5,016 | 3,826 | 197 |
| Changes to token conclusions | — | — | 88 |
| Changes to parser definitions | — | — | 13 |
| Constructing the syntax trees | 5,033 | 3,843 | 133 |
| Changes to tree conclusions | — | — | 50 |
| Changes to tree definitions | — | — | 26 |
| Proving the row equations at the chosen depth | 5,047 | 3,857 | 153 |
| Changes to row equation conclusions | — | — | 56 |
| Changes to row invariants | — | — | 10 |
| Deriving the tree layout from the key | 5,054 | 3,864 | 109 |
| Changes to layout conclusions | — | — | 35 |
| Changes to layout definitions | — | — | 10 |
| Excluding sentinel children | 5,073 | 3,883 | 153 |
| Changes to child visibility conclusions | — | — | 56 |
| Changes to child visibility definitions | — | — | 16 |
| Constructor source and generated code | — | — | 32 |
| Metadata of an inserted row | 5,089 | 3,899 | 134 |
| Changes to metadata conclusions | — | — | 47 |
| Changes to column definitions | — | — | 5 |
| Preserving the bounds of all syntax rows | 5,113 | 3,923 | 265 |
| Changes to preservation conclusions | — | — | 92 |
| Changes to the stored row invariant | — | — | 5 |
| Finite bound indices | 5,123 | 3,933 | 63 |
| Changes to index conclusions | — | — | 25 |
| Changes to the range definitions | — | — | 7 |
| Agreement between trees and decoded terms | 5,134 | 3,944 | 171 |
| Changes to quotation conclusions | — | — | 69 |
| Compact and archive keys | 5,149 | 3,959 | 56 |
| Changes to key conclusions | — | — | 37 |
| Changes to key and comparison definitions | — | — | 12 |
| Archive EQUIV tag in source | — | — | 1 |
| Reading a successful comparison from memory | 5,160 | 3,970 | 80 |
| Changes to comparison conclusions | — | — | 41 |
| Changes to status encodings | — | — | 6 |
| Comparison status across archive updates | 5,188 | 3,998 | 238 |
| Changes to update conclusions | — | — | 123 |
| Changes to update definitions | — | — | 46 |
| Changes to comparison source | — | — | 21 |
| Archive comparison on a flat vector | 5,204 | 4,014 | 152 |
| Changes to flat comparison conclusions | — | — | 85 |
| Changes to flat comparison definitions | — | — | 28 |
| Comparison updates in the backing heap | 5,210 | 4,020 | 71 |
| Changes to heap comparison conclusions | — | — | 44 |
| Changes to heap comparison definitions | — | — | 27 |
| Fresh comparisons before the success write | 5,245 | 4,055 | 202 |
| Changes to fresh comparison conclusions | — | — | 141 |
| Changes to fresh comparison definitions | — | — | 89 |
| Changes to the source of compare | — | — | 35 |
| Nested calls to archive equality | 5,277 | 4,087 | 317 |
| Changes to call conclusions | — | — | 163 |
| Changes to call definitions | — | — | 79 |
| Changes to the source of equal in call mode | — | — | 26 |
| Archive body checks and joint replay | 5,295 | 4,105 | 209 |
| Changes to body and walk conclusions | — | — | 91 |
| Changes to body and walk definitions | — | — | 51 |
| Observing the inferred type at offset seven | 5,307 | 4,117 | 132 |
| Changes to type slot conclusions | — | — | 71 |
| Changes to type slot definitions | — | — | 46 |
| Archive inference guards and type writes | 5,343 | 4,153 | 313 |
| Changes to inference conclusions | — | — | 159 |
| Changes to inference definitions | — | — | 132 |
| Changes to the source of infer | — | — | 47 |
| Ordered child calls in an archive application | 5,354 | 4,164 | 121 |
| Changes to child call conclusions | — | — | 66 |
| Changes to child call definitions | — | — | 19 |
| The archive head cache | 5,387 | 4,197 | 265 |
| Changes to head cache conclusions | — | — | 158 |
| Changes to head cache definitions | — | — | 80 |
| Changes to the source of head | — | — | 55 |
| Recursive head calls and a product cache hit | 5,412 | 4,222 | 238 |
| Changes to recursive head conclusions | — | — | 144 |
| Changes to recursive head definitions | — | — | 70 |
| Default dispatch in the archive head function | 5,419 | 4,229 | 62 |
| Changes to dispatch conclusions | — | — | 48 |
| Changes to dispatch source and node fields | — | — | 42 |
| Operand calls before a slow application | 5,430 | 4,240 | 97 |
| Changes to operand call conclusions | — | — | 58 |
| Changes to operand call definitions | — | — | 18 |
| Zero returns from the arithmetic evaluator | 5,446 | 4,256 | 136 |
| Changes to evaluator conclusions | — | — | 90 |
| Changes to evaluator definitions | — | — | 31 |
| Changes to evaluator source | — | — | 71 |
| Opening a lambda in the archive head function | 5,464 | 4,274 | 222 |
| Changes to lambda branch conclusions | — | — | 139 |
| Changes to lambda branch definitions | — | — | 32 |
| Changes to lambda branch source | — | — | 106 |
| Early returns from opening an archive term | 5,471 | 4,281 | 90 |
| Changes to early opening conclusions | — | — | 58 |
| Changes to early opening definitions | — | — | 26 |
| Changes to early opening source | — | — | 92 |
| Checking the argument up to conversion | 5,483 | 4,293 | 158 |
| Changes to conversion conclusions | — | — | 93 |
| Changes to conversion definitions | — | — | 8 |
| Reusing a head result after argument conversion | 5,501 | 4,311 | 235 |
| Changes to head reuse conclusions | — | — | 132 |
| Changes to head reuse definitions | — | — | 11 |
| Checking a cached type against a domain | 5,519 | 4,329 | 255 |
| Changes to domain check conclusions | — | — | 137 |
| Changes to domain check definitions | — | — | 38 |
| Checking the body of an archive declaration | 5,529 | 4,339 | 171 |
| Changes to body check conclusions | — | — | 82 |
| Changes to body check definitions | — | — | 59 |
| Finding the comparison row | 5,541 | 4,351 | 188 |
| Changes to comparison lookup conclusions | — | — | 105 |
| Changes to comparison lookup definitions | — | — | 44 |
| Publishing a bucket and its collision link | 5,562 | 4,372 | 237 |
| Changes to bucket publication conclusions | — | — | 141 |
| Changes to bucket publication definitions | — | — | 35 |
| Changes to bucket publication source | — | — | 52 |
| Bounding stamps across archive resets | 5,573 | 4,383 | 135 |
| Changes to reset conclusions | — | — | 73 |
| Changes to reset definitions | — | — | 35 |
| Changes to generation source | — | — | 41 |
| Preserving links across four memo columns | 5,581 | 4,391 | 115 |
| Changes to memo column conclusions | — | — | 62 |
| Changes to memo column definitions | — | — | 37 |
| Dropped collision link in the archive store | — | — | 1 |
| Bounding resets by the declaration vector | 5,603 | 4,413 | 267 |
| Changes to reset bound conclusions | — | — | 135 |
| Changes to reset bound definitions | — | — | 96 |
| Changes to reset bound source | — | — | 60 |
| Reading back the family group | 5,620 | 4,430 | 217 |
| Changes to family group conclusions | — | — | 103 |
| Changes to family group definitions | — | — | 74 |
| Preserving imported groups through joint replay | 5,626 | 4,436 | 109 |
| Changes to imported group conclusions | — | — | 59 |
| Change to the group field offset | — | — | 1 |

The first two C readers and the independent checker rejected 65 new inputs
per build. Of those, 24 were refused by the readers, 21 changed the
projected operations and 20 changed the proof or its definitions.
This includes two further refusals for macros that refer to the entry
point or introduce a pragma. After those checks were added, the
generated entry reader was rebuilt and all 21 of its controls were run
again. Its normal output and each accepted mutation's output matched
the projections already checked by HOL.

The next stage added 38 malformed C cases, 14 changed projections
and nine changes to the formalization. The cases include returning
zero on every driver failure, reading a different stop slot, changing
the newline test, bypassing the section transition and changing the
arena used by requests. The initializer stage added 24 malformed C
cases, six changed projections and five changes to the formalization.
The tests cover the caller's empty vectors, reservation sizes, word
index and capacity guards, both fills, key fields and the post-load
arena. The numeric driver and initializer runs also repeated all 21
earlier `mainread` controls.

The four registration stages added 102 controls per build. The readers
refused 54 malformed C inputs. A changed seventh literal failed source
comparison. HOL replay rejected 15 changed C projections, 31 changes
to the formalization and a source binder rename that preserved the
de Bruijn tree. The next five stages added 81 formal changes.
They cover the next visible byte, token endpoints, scope, argument
order, the registration prefix, agreement with the independent
grammar, the term and type handles and the cache update. The
flat-store controls include changing the row, the word offset, the
stride and the link at the end of the row.

The return and store stage added 18 malformed C inputs and one changed projection.
Changing the generated write offset from six to seven changes the
projection and fails at `FvTransfer`. The reader tests also change the
closure check, address computation, bounds checks, destination vector,
stored value and returned handle. The reader accepts generated C with
LF line endings. It refuses a carriage return anywhere in the input
to avoid disagreements about where a line comment ends.

The early return and immediate reuse stages added eleven changes
to the formalization. They include reading the pre-store vector,
swapping the term and type, dropping cache reachability and testing
the wrong handle. Five C tests change the two offsets
separately, reverse the zero test, reload from the rule vector or
return the input handle. Each changes one line in the generated C.

The backing storage stage added ten changes to the formalization and
four to the generated C. These cover both addition guards, the sum,
the strict length check, the word codec, preservation of other live
cells, the assigned word and use of the correct output buffer.

The entry stage added ten changes to the proofs and eight to generated C.
Three C changes reached the checker. Replacing the depth comparison or
the charge failed at `FgCharged`, and shifting the closure read failed
at `FgClosed`. The reader rejected the other five changes. The 56 previous
cases for this reader were repeated in both builds. The next two stages
each added ten proof changes, including a wrong return on a miss, an
incorrect budget equation, an earlier tag collision and reuse of the
input state after a write. Twelve heap cases change the address
recurrence, separation, pre-state and post-state, selected slice,
write target, reload and budget bound.

The instruction tests change branch conditions, runtime failures,
arithmetic, address selection and updates. Six edits to generated C
failed recognition in `primread ops`. Eight other C edits changed the
projected commands and failed HOL checking with the original lookup
definitions held fixed. Ten mutations target the instructions and their
inversion proofs. The next twenty cases include a wrong operand,
a second call on the old heap, a wrong registration, a changed
return value and removal of the cache reachability premise. Five
further checks change the resumed frame, second result, disjointness,
rule pointer and second call's final heap.

The driver has 25,762 refusal cases. The table counts each case once.
Earlier proof and goal prefixes were compared byte for byte. When
five earlier files received comment edits, the comparison excluded
only comment lines. The store stage introduced the projected constant
`LuCache` and used it in `FvAfter`. The entry stage added three
definitions to the lookup projection. Removing just these definitions
reproduced the previous derivations. All earlier required conclusions
remained byte-identical. In both builds, rerunning the source and
generated C readers and assembling the proof files in driver order
reproduced the 3,700,030-byte prefix. The next four proof and goal
pairs extended it to 3,717,235 bytes. The forty decoder and heap
pairs extended that input to 3,862,509 bytes.

Both builds replayed the complete positive input at each of these
seven further stages. The 13 finite decoder mutations ran on the
full input for that stage. The remaining 41 new mutations ran with
the same checkers on the corresponding proof files, required goals
and their transitive dependencies. Each changed proof had to fail
at the named declaration. The controls include a wrong child, a
swapped head and type, the wrong write address, using the input heap
for the second call, a different decoder, and a different returned
word. Two further controls kept every proof intact and reversed the
arguments of `KsMember` in `DzComputed` or `KxHas` in `DzObserved`.
Both were checked on the complete input.

The six constructor stages added 43 proof and goal pairs. Both builds
replayed the full positive input at every stage. Of 79 new controls,
58 changed a proof or definition and ran with the corresponding goals
and transitive dependencies. The reader refused 12 edits to generated C.
Seven other C edits changed an operand and reached HOL, which refused
the altered projection at `EzStore` or `EzGate` on the full input for
that stage. Two further controls kept the proofs intact and reversed
the arguments of typing in `EzComputed` or membership in `EzObserved`
on the full 3,959,961-byte input. The driver above runs all controls
against its assembled inputs.

The next eight stages added 42 proof and goal pairs. Both builds
replayed the complete positive input at each stage. The 79 proof
and definition mutations used the affected files, goals and their
transitive dependencies. They include reading the type cell as the
head, losing a bucket update, appending the inferred handle instead
of the parsed one and using a decoder from a different state.
Four additional tests kept all proofs intact on the full
4,159,798-byte input. They swapped the arguments of membership in
`FxObserved` and typing in `FxComputed`, replaced the plain loop's
final arena with its initial arena and exchanged the certificate's
two stop positions in `FySound`.

The rule prefix stages added eight proof and goal pairs. Both builds
replayed each complete input and checked 13 further mutations with
their dependencies. These include reading one rule past the incoming
count, presenting the output vector as the input, using the ninth
prefix at call eleven, and exchanging the last two calls. These
stages produced a 4,198,993-byte input.

The head and sort stages added 36 theorems in 34 proof and goal pairs. Both builds
replayed the complete positive input at each stage. The 72 proof
mutations ran with the affected files and their dependencies.
Of 45 edits to generated C, [headread](headread.mkt) refused 35.
The other ten each changed a projected operand and the checker
rejected each at `HzCode` on the full projection-stage input.
Five edits kept every proof intact on the 4,315,199-byte input.
They changed the returned level in `HzRun`, the plain endpoint and
certificate boundaries in `HzSound`, and the argument order of typing
and membership in `HzComputed`. The driver runs all controls against
the current assembly when invoked from scratch.

The recursive head and replacement stages added 59 theorems and
59 required conclusions. The traversal stage revised the machine
rules and replayed the earlier derivations with the added rule,
including separate proofs of its interpretation and declarative
validity. The first 40 proof mutations were repeated after this
revision. In all, 122 new proof mutations ran with the affected
modules and their dependencies. Both builds repeated the previous
45 generated head controls and checked 90 new ones. Of the 90,
the reader refused 69 and the checker rejected 21 changed operands
at `JzCode` or `RzCode`. Six more tests kept all derivations intact
on the 4,465,780-byte input and changed the opening order, final
state, quoted result or one of the equality conclusions. These are
staged refusal counts. The full positive input includes every module.

The two closing stages added 29 theorems in 21 proof and goal pairs.
Both builds replayed each complete positive input and repeated the
135 earlier generated head controls. The reader refused 29 new C
edits. The checker rejected seven changed operands at `LzCode` and
42 proof mutations with the affected modules and their dependencies.
Three further tests kept all proofs intact on the 4,545,383-byte
input. They changed the result heap for typing, the type handle for
membership or the reopened tree in the required conclusions.

The two valuation stages added 17 theorems in eleven proof and goal
pairs. Both builds checked 43 proof edits with their transitive
dependencies and replayed both complete positive inputs. On the
4,576,327-byte input, three tests changed just the conclusions.
They substituted the original tree for the closed tree, the opened
body for the binder body, or the intermediate type handle for the
returned PI handle.

The identity case added six theorems in five pairs. Both builds
checked 20 mutations with the affected dependencies. Appending the
five pairs to the identical reader outputs gave the same 4,597,923
bytes in both builds. Three further tests kept every derivation
intact on that input and changed the result handle, the body in
the typing conclusion, or the codomain in the membership conclusion.

The beta stages added 41 theorems and 41 required conclusions in
31 pairs. Both builds repeated the 171 generated head controls and
ran 29 more. The reader refused 26 edits. The other three changed
the first depth increment, the lambda tag or the second increment.
The checker rejected each changed projection at `NzCode`. The four
earlier projections were byte-identical. Both builds checked 124
proof edits with the affected modules and their dependencies.
Three conclusion edits ran on the full 4,683,302-byte input and
three on the full 4,728,507-byte input. They kept the derivations
intact. These counts combine staged runs. The driver also supports
running the entire refusal suite against one final assembly.

The sort instance added 16 theorems in 13 pairs. Both builds
checked 61 proof edits with their dependencies and three changed
conclusions on the 4,776,259-byte input. The conclusion tests
exchange the two sorts separately in the declarative type, the
declarative equality and set membership. The new kernel unit test
changed the generated test code. Repeating the source and C
projections gave the same definitions and telescope rows in each
build.

The argument memo proof added 34 proof mutations and three changes
to the required conclusions of the 4,804,906-byte input. For the
application branch both builds repeated 200 earlier `headread` and
78 earlier `primread` cases. The new checks rejected 33 malformed
application bodies and 12 changes to dispatch and return. Six more
changes yielded different operands and failed at `SzCode`. The
proof tests ran 111 mutations with their dependencies. Four changes
to required conclusions used the full 4,834,842-byte trace input.
Six more used the 4,922,552-byte recursive synthesis input. These
are staged counts. No mutation test substitutes for checking the
positive derivations and independent claims.

The comparison stage repeated 239 head reader controls and added
30 structural refusals and nine changes to projected operands. All
nine failed at `TzCode`. The six earlier reader modes emitted
byte-identical definitions. Both builds ran 37 proof mutations with
their dependencies and six conclusion changes on the 4,956,591-byte
input. The new kernel tests preserved the projections of both the
Makoto source and generated C.

The structural comparison stage repeated 278 earlier reader cases.
The reader refused 36 new changes to generated C. Six other changes
altered the projected instructions and failed at `UzCode`. Both builds
checked 72 proof edits with their dependencies and seven changed
conclusions on the complete 5,030,325-byte input. These counts span
the staged runs.

The neutral stage repeated 320 earlier reader cases. It rejected
32 new changes in the reader and six changes to operands at `VzCode`.
Both builds ran 44 proof mutations with their dependencies and six
changes to the required conclusions on the 5,075,036-byte input.
The bucket and constructor proofs added 20 proof mutations and six
full-input conclusion changes at 5,097,883 bytes. The reader and
proof controls were run in stages. The complete inputs include every
earlier proof and required conclusion in driver order.

For speculation both builds repeated all 358 earlier head reader
cases. The reader rejected 52 additional changes to the generated C.
Six altered projections failed at `XzCode`. The three proof stages
rejected 27, 96 and 15 mutations respectively with their dependencies.
Eight changes to required conclusions kept the derivations intact
and used the complete 5,266,691-byte input. Both builds also ran the
six dependent kernel tests and the 1,506-theorem certificate.

The two binder stages added 54 proof mutations with their dependencies
and seven changes to independent conclusions on the 5,359,212-byte
input. The seventh kernel test exercises both binder tags. Both
builds ran the kernel tests and the 1,506-theorem certificate again.

For the counter proof, both builds repeated the 416 earlier head
reader cases. The reader rejected 19 new changes. An increment of
two changed the projection and failed at `ZzCode`. The two stages
added 50 and 39 proof mutations checked with their dependencies, plus
eight and seven conclusion changes checked against the full derivations.
The inputs were 5,416,971 and 5,465,020 bytes. The total counts the
controls across stages. It is not a rerun of all earlier mutations
against the last book.

The physical operation stage added 39 proof mutations with their
dependencies and seven changes to the independent conclusions on
the 5,517,679-byte input. Appending this stage to the two separately
assembled books reproduced identical inputs. An independent rebuild
of the ordinary checker accepted the same file.

The bucket stage repeated the 19 earlier node reader cases. Of the
22 new cases, the reader refused 19 and three changed the projected
operands and failed at `ZcCode`. Both builds checked all 41 with
the reader proofs and their dependencies. They also rejected 56
proof edits with their dependencies and eight changes to conclusions
against the full book. Generating both node projections from each
build and extending its previous book reproduced the same 5,586,785
bytes. The independent ordinary rebuild accepted this input too.

The common decoder added 46 proof edits checked with their
dependencies and eight altered conclusions checked with the full
derivations in both builds. Extending each book yielded identical
5,640,194-byte inputs. The independent ordinary rebuild accepted
the same input.

The binary allocation stage added 36 proof edits checked with their
dependencies and seven altered conclusions checked on the full book
in both builds. Appending this stage to each regenerated book gave
the same 5,690,485 bytes. The independent ordinary rebuild accepted
that input. The instrumented checker used 186,760,459 work units.

The type-cache stage added 28 theorems and 28 required conclusions.
Appending the new files to the two preceding books independently
gave identical 5,789,116-byte inputs. Reassembling the source files
in driver order with each build's generated definitions reproduced
the same bytes. Both builds and the separate ordinary rebuild
accepted the full book. Both builds rejected 76 proof mutations
on their dependency closures and ten altered conclusions against
the full book. Earlier controls retain their staged results. The instrumented
ordinary checker used 195,054,284 of 200,000,000 work units, leaving
4,945,716. Its peak term vector contained 6,321,918 words.

The traversal stage added 37 theorems and 37 required conclusions.
The two builds reproduced the earlier row and bucket projections
byte for byte. Both accepted the full 5,871,792-byte book, as did
the separate ordinary rebuild. The instrumented replay charged
197,067,071 units with a peak of 6,321,918 term words. Both builds
repeated 41 node reader cases. Of the 15 additional C edits, the
reader rejected 12 and three changed the projected comparison
operands and failed at `ZgCode`. Both builds rejected 69 proof edits
and 14 changes to the required conclusions.

The eight-write construction added 13 theorems and 13 required
conclusions. Both builds and a separate ordinary rebuild checked the
full 5,908,611-byte book. Reassembling the source and each build's
generated definitions in driver order reproduced the same bytes.
The instrumented ordinary checker used 197,705,589 of 200,000,000
work units. The peak term vector contained 6,321,918 words.
Both builds rejected 41 proof edits and 11 changed conclusions.

For the traversal and eight-write stages the positive runs used
the entire book. The negative runs grouped the affected conclusions
and retained their transitively referenced declarations in book
order, including the projected definitions used by those proofs.
Each group passed before mutation. The tests required refusal at
the named declaration for proof edits and changed conclusions.
Both builds additionally repeated the change from the post-debit
budget to the starting budget in the final `ZhNode` conclusion with
the entire book loaded. They rejected it at the same declaration
and byte. The kernel, node reader and independent checker unit
tests passed in both builds. The driver above replays the full
book for these tests. The staged
total includes earlier results from their respective runs.

The eight-write book left 2,294,411 units. To estimate the
cost of future extensions, separate instrumented Makoto builds ran
the identical 3,585-theorem traversal input. With the existing
placement formula, increasing `WALKS` from 65,536 to 262,144 reduced
the charge from 197,067,071 to 193,110,574 units. Spreading the
larger cache's entries with `(n/6 + 43*op + 1777*cut + 7919*d) % WALKS`
reduced it to 192,009,934. Enlarging only the term table to
2,097,169 or 4,194,301 buckets used 194,014,037 or 192,170,304 units
respectively. All four experimental builds passed the checker unit
tests and returned the same counts and exit status. The larger
caches need more memory. These experiments left [the checker](meta.mkt)
and its replay limits unchanged.

The forward scan stage extended the traversal cache to variable
shifts and instantiations. The checker records a result only after
a successful traversal, including any required weakening of the
argument. The generation, term index, cutoff, recursion depth and
tagged operand must all match. Entering a cached traversal still
checks depth and spends fuel. A unit test covers cutoff changes,
weakening a substituted variable, a refused descent to depth 1,025,
index reuse and exhaustion on a hit.

Four instrumented ordinary builds checked the same 5,908,611 bytes.
Each exited successfully with identical counts and a peak term
vector of 6,321,918 words. The larger table uses the spread formula
above and needs an additional 9 MiB for its slots on this host.

| Variable results cached | Slots | Work units | User CPU seconds |
| --- | ---: | ---: | ---: |
| No | 65,536 | 197,705,589 | 6.44 |
| Yes | 65,536 | 191,562,211 | 5.82 |
| No | 262,144 | 192,655,731 | 6.82 |
| Yes | 262,144 | 184,888,954 | 6.30 |

The last configuration leaves the most proof budget. The timings
are single measurements. The ordinary and sanitizer builds passed
the unit tests, 28 logic controls, both previous full books and the
135 proof and conclusion changes from the traversal and eight-write
stages on their respective dependency closures. Both reproduced
the full-book refusal for the changed `ZhNode` return budget.

The forward scan book has 6,023,488 bytes and charged 196,348,624
units. The metadata book has 6,094,067 bytes and charged 199,048,105,
leaving 951,895 of 200,000,000 units. Both retained the same peak
term vector. Each full book was assembled with each build's generated
definitions and compared byte for byte against the driver order.
A separate ordinary checker build reproduced the same generated C
and accepted both inputs. The new proof and conclusion changes used
five dependency groups per stage, each checked before mutation.
The ordinary and sanitizer builds produced matching refusal traces
for all 127 of these changes. Both also rejected the entire book
with membership reversed in the last `ZjSound` goal at byte 6,094,065.
The metadata tests also changed the tag choices, child fields,
guards, arithmetic and assignments in the generated C. Both node
readers rejected all 12 changes and repeated the earlier 56 cases.
These are staged checks. The complete driver applies its changes
to the entire book.

The independent checker's application comparison now uses congruence.
If the two interned applications have the identical function term,
equality of their arguments suffices. The recursive argument comparison
spends fuel and increments depth. Unequal arguments still require
head reduction since a function can discard its argument. If neither
application reduces, the disagreement already found is decisive.
Without this last check a chain of rigid applications could repeat
the same failing comparison at each level. A unit test covers that
case, conversion under a common function, a constant function,
different heads, exhaustion and the depth limit.

On the same 6,094,067-byte metadata book the instrumented ordinary
checker charged 199,048,105 units before congruence and 180,323,151
afterwards. Both runs accepted all 3,649 theorems and 2,459 required
conclusions. The peak term vector fell from 6,321,918 to 6,117,708
words. Single user CPU measurements were 6.72 and 6.42 seconds.
Neither the budget nor the proof rules changed.

The first reachability book exhausted the budget at the earlier
`ZaSound` conclusion, although its new dependency group passed by
itself. The new theorem used `JzLen at rows` where the synthesis tree
of `ZfSound` uses `fn A RwAddr (at (rows A) BiZ)`. Spelling out that
same function in the new theorem and its required conclusion avoids
expanding the trees to compare them. The final 6,170,462-byte book
charged 181,574,132 units, leaving 18,425,868. Its peak term vector
still contained 6,117,708 words. Each build's projected definitions
and current sources reproduced the identical book in driver order.

The rebuilt ordinary and sanitizer checkers passed the unit tests,
28 logic controls, both previous full books, 68 node reader cases
and the 127 forward scan and metadata mutations on their dependency
groups. Both repeated the full-book membership refusal at `ZjSound`.
Both checkers and a separate ordinary build accepted the reachability book.
The five new groups passed with the rebuilt checkers and with the
earlier comparison code. All three produced matching refusal traces
for 48 proof edits and 19 changed conclusions. On the full input
both rebuilt checkers rejected the reversed typing judgment in
`ZkSound` at byte 6,170,460.

The first vector proof stopped in `ZlSound`. Using a common expression
for the word length let the focused replay finish, but the whole
book exhausted its budget at the earlier `ZiSound` goal. Comparing
the same 187 theorems and two conclusions took 29,345,322 units.
Writing the store as a local function applied to the two metadata
values reduced this to 23,816,292 units. Using the same length
application on both sides of the push comparison alone took
10,745,512 units. Together these changes took 4,804,371 units.
All four versions checked the same required conclusions.

The 6,243,967-byte vector book used 182,760,005 units and reached
6,117,708 words of term storage. The two assemblies from the projected
definitions matched byte for byte. Ordinary, sanitizer and separate
ordinary builds accepted the full book. The ordinary and sanitizer
builds rejected 52 proof edits and 19 changed conclusions in five checked groups.
On the entire book both rejected reversed membership at `ZlSound`
at byte 6,243,965.

The initialization book used 182,935,007 units on 6,267,619 bytes.
The two assemblies were identical. The three builds accepted the
complete book. The ordinary and sanitizer builds rejected 15 proof
edits and six changed conclusions in two checked dependency groups.
Both builds produced matching refusal traces for these and the
preceding 71 cases. Both rejected the reversed typing judgment in
the last `ZmSound` conclusion at byte 6,267,617 on the entire input.

The physical initialization book used 183,193,735 units on 6,311,304
bytes. Both builds repeated the 30 existing initializer controls and
rejected 12 more. Changing the fresh counter to one fails in the default
reader. In `stores` mode it changes the projection and fails at `ZnCode`.
The other edits cover the target field, loop inputs, push and reserve
order. The builds rejected 37 proof mutations and 13 changed conclusions
in two checked dependency groups, and reversed membership at `ZnSound`
at byte 6,311,302 on the complete input.

The allocation history book used 183,722,170 units on 6,364,922 bytes.
Both assemblies matched. Ordinary, sanitizer and separate ordinary
builds accepted both complete books. The ordinary and sanitizer builds
rejected 39 proof mutations and 17 changed conclusions in two checked
dependency groups. These include the `McYes` definition used by the
flag mutation. Both rejected reversed typing at `ZoSound` at byte
6,364,920 on the complete input. Refusal traces matched between builds.
The final proof spells out the scan application as in the required
conclusion. The earlier version with a reducible abbreviation on one
side failed comparison. The goal and checker limits are unchanged.

The constructor history book used 184,487,356 units on 6,442,314
bytes. Both assemblies matched. Ordinary, sanitizer and separate
ordinary builds accepted the complete book. Ordinary and sanitizer
replays rejected 46 proof edits and 18 changed conclusions in seven
checked dependency groups with matching traces. Both rejected reversed
membership at `ZpSound` at byte 6,442,312 on the full input.
The first version exhausted the budget at `WzSound`. Spelling out
the same scan, row count and length expressions throughout reduced
the cost on the 1,001-theorem group for the final conclusion from
113,492,820 to 30,473,760 units. The conclusion, checker and
limits were unchanged.

The recursive constructor book used 185,469,507 units on 6,484,614
bytes. The assemblies matched. All three builds accepted the book.
The ordinary and sanitizer builds rejected 25 proof edits and six
changed conclusions in five checked dependency groups with matching
traces. Both rejected reversed membership at `ZqSound` at byte
6,484,612 on the complete input.

The first combined run stopped at `ZrLift`. Reusing the same scan and
row expressions in the goal as in the proof brought the book within
the limit. Expanding those local names reproduced the earlier goal
byte for byte. The resulting 6,542,138-byte input used 199,154,450
units and passed all three builds.

Expanding the stored row and bucket write inside the eight pushes
was costly. [ZrFields](meta/invert-zr-post.goal) checks the expansion
for an arbitrary predicate on those two arguments. With this fact
checked separately, the same 60 derivations and three required
conclusions used 953,953 units in place of 12,975,768 for the
expanded comparison. Both ordinary and sanitizer builds also accepted
the expanded comparison on those derivations. The checker and limits
were unchanged.

The resulting 6,543,182-byte book used 187,153,425 units. Ordinary,
sanitizer and separate ordinary builds accepted the complete book.
Both assemblies matched. The ordinary and sanitizer builds rejected
49 proof edits and 13 changed conclusions in five checked dependency
groups with matching traces. Both rejected reversed membership at
`ZrSound` at byte 6,543,180 on the full input.
All three builds also repeated the 28 logic and framing controls.
The remaining controls were run at their respective stages.

The `metatheory-book` command rebuilt the checker and projections
from a frozen source copy with the seed built from the pinned
snapshot. Its output matched the 6,543,182-byte replay input exactly.
The command refused a missing or empty output path, an existing file
and a dangling symlink. These four command checks are separate from
the proof refusal count.

An initial version of [ZsExecute](meta/invert-zs-execute.goal) used
different but convertible expressions for the same heap addresses,
lengths and capacities. The full check exhausted its budget. Sharing
the layout definitions with `ZsNode` reduced the cost of the same
114 derivations and three conclusions from 133,215,355 to 4,174,677
units. Both versions passed this focused check, including the
reversed execution from a finite path. The checker and its limits
stayed fixed.

The lookup proofs added 47 proof edits and 24 altered conclusions.
The reserve proofs added 30 edits and 13 altered conclusions. Each
set ran in five dependency groups with matching ordinary and sanitizer
traces. The reader rejected 14 changes
to the generated C, covering the arithmetic guards, allocation,
publication, call site and unrelated changes to the node body.
Both builds and a separately compiled ordinary checker accepted the
6,653,924-byte book. Its check used 192,630,971 of 200,000,000 fuel
units. The three builds also agreed on the 28 logic and framing
cases. Both ordinary and sanitizer builds repeated the previous
68 node reader controls and rejected a reversed membership at
`ZtSound` on the full book, at byte 6,653,922. A rebuild with
`metatheory-book` and the pinned seed produced the same bytes.
The earlier controls remain staged.

The live data extension preserved that derivation prefix and every
earlier conclusion byte for byte. Both reader assemblies matched
the extended 6,680,886-byte input. Ordinary, sanitizer and separate
ordinary builds accepted it. Replay used 192,798,507 of 200,000,000
fuel units. The ordinary and sanitizer builds rejected 36 proof
changes and 13 changed conclusions in five dependency groups with
identical traces. Both also rejected a change to the full input at
`ZuAppend`, byte 6,680,884. That change passes the logical heap to
the continuation that must hold on the observed heap. The separate
build rejected that change and a reversal of membership at
`ZtSound`, byte 6,674,597.

The constructor history extension preserved the preceding derivations
and conclusions. Both reader assemblies matched its 6,821,391 bytes.
Ordinary, sanitizer and separately compiled ordinary checkers accepted
the book. Instrumented replay used 196,545,417 of 200,000,000 fuel
units. Ordinary and sanitizer runs agreed on 70 proof and 52 goal
refusals in eleven dependency groups. The final push control adds a
unit to the remaining budget. Substituting the input budget for the
output budget makes an equivalent expression because the push
preserves it. The full input with the physical heap substituted in
the logical reachability conclusion failed at `ZvHistory`, byte
6,821,389. The separate build also refused reversed semantic
membership at `ZtSound`, byte 6,781,126.

The guarded-call extension preserved those prefixes and both reader
assemblies reproduced its 6,840,858 bytes. Ordinary, sanitizer and
separately compiled ordinary checkers accepted the full input.
Instrumented replay used 196,716,232 units. Ordinary and sanitizer
runs agreed on ten proof and four goal refusals in three dependency
groups. Changing the final field read
to use an input operand in place of the returned handle failed at
`ZwFollow`, byte 6,840,856. The separate build also refused reversed
membership at `ZtSound`, byte 6,795,501.

Recursive replacement used 197,898,823 units on 6,907,384 bytes.
Ordinary and sanitizer runs agreed on 40 proof and 16 goal refusals
in five dependency groups. Swapping the PI operands in the complete
input failed at `ZyLambda`, byte 6,907,382. The separate build also
refused reversed membership at `ZtSound`, byte 6,847,329.

The lambda typing extension used 198,237,297 units on 6,930,680
bytes. Both reader assemblies reproduced the new derivations and
goals at each stage and both earlier prefixes were preserved.
Ordinary and sanitizer runs agreed on 14 proof and five goal refusals
in three groups. Reading the inferred type from the entry heap failed
at `ZaaSound`, byte 6,930,678. The separate build also refused reversed
membership at `ZtSound`, byte 6,863,414.

The installed seed and the pinned snapshot produced different C.
With seed C digest
`5db78503a2ffc599d238c15156fbbfa27198463c48bedf70be409fdeb9986d2e`,
unoptimized and optimized builds of the seed emitted identical C
for `kernel.mkt`, `headread.mkt` and `meta.mkt`. Compared with the
earlier staged build, the new kernel and checker translations each
added only two unused helpers, `signed_view` and `signed_push`.
All 26 C reader invocations matched the staged outputs with both
the installed and pinned translations. The pinned rebuild used a
fresh `headread` and the other staged readers. Ordinary and sanitizer
builds each passed the 3,890-theorem input and the 19 unit tests
across the kernel, head reader and checker. Both also repeated 28
earlier changes to the generated code on the dependency group for
`JzCode`, `RzCode` and `LzCode`. Those repeat tests add no cases
to the staged total.

The local identity extension kept both 3,890-theorem prefixes. Both
reader assemblies reproduced its 6,969,008 bytes. Instrumented replay
used 198,468,893 units, leaving 1,531,107 of the original budget.
Both pinned rebuilds accepted this input too. Ordinary and sanitizer
runs agreed on 22 proof and 11 goal refusals in three groups.
Reversing the independent typing
judgment failed at `ZabSound`, byte 6,969,006. The separate build also
refused reversed semantic membership at `ZtSound`, byte 6,892,542.

For the physical history extension, two builds from the pinned Makoto
seed differed only in the term table size. Both accepted the same
7,012,576-byte intermediate input of 3,917 theorems and 2,727
conclusions. The uninstrumented runs returned identical output and
status. The work counts below come from instrumented runs. The time
and memory measurements come from one ordinary run of each build
on a shared host.

| Term buckets | Work units | User CPU seconds | Peak resident bytes |
| ---: | ---: | ---: | ---: |
| 1,048,573 | 199,100,218 | 6.50 | 83,820,544 |
| 4,194,301 | 194,182,452 | 6.28 | 108,691,456 |

The full 7,082,737-byte input retained both 3,901-theorem prefixes.
Assembly using the two sets of reader outputs reproduced identical
bytes. The smaller table ran out of fuel at `ZvClose`, byte 7,003,025.
With the larger table the instrumented build used 195,899,103 of
200,000,000 units. The probe charge, equality test, depth bound and
term limit are unchanged. The checker unit tests and 28 logic
refusals passed with both table sizes and under sanitizers.

Ordinary, sanitizer and separate ordinary builds accepted the full
book. Each also passed six positive dependency groups and rejected
80 proof edits and 29 changed conclusions at the named declarations.
The smaller table agreed on all six groups and their refusals.
Reversing the typing judgment on the complete input failed in all
three current builds at `ZacSound`, byte 7,082,735. The separate
build also rejected reversed semantic membership at `ZtSound`,
byte 6,978,518. The earlier tests retain their staged results.

The 7,219,398-byte book through the lambda cache write retains the
3,930-theorem derivation and conclusion prefixes. A fresh
`metatheory-book` run with the seed built from the pinned snapshot
reproduced the same bytes. The instrumented checker used
198,140,914 of 200,000,000 units. Ordinary, sanitizer and separate
ordinary builds checked the entire book. Reversing the independent
typing judgment failed at `ZadSound`, byte 7,219,396. The separate
build also rejected reversed membership at `ZtSound`, byte 7,081,672.
Each build checked six positive dependency groups and rejected 85
proof edits and 32 changed conclusions at the named declarations.
The groups cover both recursive calls, substitution, allocation,
transport of operands, the memo slot and the returned judgment.
The ordinary and sanitizer builds of `headread` also matched on the
head, fresh, replacement and closing projections and rejected 143
existing generated-code edits. These repeated checks are included
in the earlier stages of the table.

The 7,313,623-byte book through `ZaeSound` preserves both prefixes
of the 3,962-theorem book. Fresh `metatheory-book` runs using the
seed built from the pinned snapshot reproduced identical bytes before
and after grouping universal eliminations. The first checker used 199,679,265
of 200,000,000 units. Ordinary, sanitizer and separate ordinary builds
checked the full input and rejected reversed membership at `ZaeSound`,
byte 7,313,621. The separate build also rejected reversed membership
at `ZtSound`, byte 7,154,978. All three passed the six positive
dependency groups and rejected 61 proof changes and 18 changed
conclusions at the named declarations. The groups exercise the
returned sort, local counter, scope, source operands, opening path,
paired heaps, quotation under a changed valuation and final typing.

#### Checking consecutive universal eliminations

The checker in [meta.mkt](meta.mkt) can now instantiate up to eight
literal universal binders in one traversal. The domains are simple
types. It checks each argument's role and type, including unused
arguments. It stops at an implication, a head requiring reduction,
the end of the application or the group limit. At a cutoff of `c`,
indices below `c` stay bound. The next indices select arguments in
reverse order, weakened by `c`. Higher indices decrease by the group
length. The traversal starts at depth one less than that length to
account for the skipped binders.

The private lists have their own tag. Interning compares both fields
of each cell, so the traversal cache uses the identity of the complete
list. Each list step spends work. The existing generation check
prevents a reused index from retrieving a result for a discarded list.
A unit test compares 25 pairs of open arguments against successive
single substitutions under a universal binder and a lambda. It also
checks reordered lists, scratch reuse, depth refusal and exhaustion.
The driver checks a ten-argument theorem followed by an implication,
then rejects eight changes to roles, types, order, arity and evidence.

On the same 7,313,623 bytes, instrumented replay used 199,679,265
units before grouping and 185,234,490 after it. The peak term vector
fell from 6,117,708 to 6,080,982 words. Single ordinary runs used
6.30 and 6.06 user CPU seconds respectively. The limits and logical
rules are unchanged. Both algorithms checked the full book and all
36 logic and framing controls. Reversing the independent typing
judgment alone also failed at `ZaeSound` in both algorithms.
Ordinary, sanitizer and separate ordinary builds of the grouped
checker repeated the six positive groups and the 79 refusals with
matching traces. The checker implementation remains trusted. The
comparison checks agreement on these inputs.

#### Checking lambda entry and repeated local inference

The book through `ZafSound` has 7,469,812 bytes. The ordinary,
sanitizer and separate ordinary builds accepted it, then refused the
reversed typing judgment at byte 7,469,810. The six dependency groups
had 61, 46, 19, 14, 6 and 6 refusals, including a changed conclusion
for every new theorem. Each group first passed with the original
derivations and goals.

The four local memo theorems extend the book to 7,490,772 bytes.
The same builds accepted it and rejected the swapped term and type
in `MzUnder` at `ZagSound`, byte 7,490,770. The separate build also
rejected reversed semantic membership at `ZtSound`, byte 7,294,075.
The four-theorem group used 147 theorems including dependencies,
four required conclusions and 24 refusals. These tests change the
free maximum, the memo field, the heap used for the read, the
stored value, the second dispatch and the typing hypothesis.
Instrumented replay spent 186,471,878 and 186,644,725 units on
the respective books under the unchanged 200,000,000 limit.
The full positive checks include all earlier proofs. The refusal
total counts staged checks across revisions.

For the scoped memory path, the driver rebuilt the 4,015-theorem
prefix from the pinned seed. Appending the nine memory proofs and
their goals with the final driver's assembly loop reproduced the
7,517,967-byte input. Instrumented replay used 186,706,979 units.
The positive dependency group checked 178 theorems and nine required
conclusions before 39 refusals. Removing only the local hypothesis
from the final judgment was also rejected on the full book at
`ZahSound`, byte 7,517,942. The separate ordinary build rejected
reversed semantic membership at `ZtSound`, byte 7,314,923.

The nested binder stage preserved the preceding derivations and
conclusions byte for byte. Running `check.sh metatheory-book` with
the pinned seed reproduced the complete input byte for byte.
The 7,626,784-byte book used 187,065,446
of the 200,000,000 units in an instrumented run. Each build checked
the full book. The 136 new refusals ran on four smaller inputs.

| Required group | Theorems | Conclusions | Refusals |
| --- | ---: | ---: | ---: |
| Scope, opening, closing, quotation and memory | 134 | 25 | 102 |
| Probe, store and local call | 114 | 3 | 16 |
| Lambda execution | 174 | 1 | 8 |
| Empty scope and root semantics | 348 | 2 | 10 |

Both builds rejected reversing membership in the full book at
`ZaiSound`, byte 7,626,782. A separate build also rejected that
change and a reversal at `ZtSound`, byte 7,398,912.
An extra full-book check replaced the absence of free locals in
`ZaiSound` with zero loose bound indices. The separate checker
rejected the changed goal at byte 7,626,766. This check is outside
the driver's count.
Swapping the two introduction rules in `ZaiLam` passed a separate
positive check. [The two lambda codes](meta/guards.proof) have
identical definitions. Selecting the formation rules in their place
failed as required.

The local domain stage added 34 theorems and 34 required conclusions.
The earlier derivations and goals remained byte-identical. The new
7,783,008-byte input used 190,933,549 units with the same fuel limit.
The pinned-seed `check.sh metatheory-book` run reproduced the input
byte for byte.
Ordinary, sanitizer and separately built checkers each accepted the
entire input. All three also replayed these six groups of dependencies
before testing the edits to each group.

| Required group | Theorems | Conclusions | Refusals |
| --- | ---: | ---: | ---: |
| Serial history, fields and heap transfer | 141 | 24 | 93 |
| Nested lambda and local calls | 195 | 2 | 14 |
| Root guard and quotation | 368 | 1 | 6 |
| Bucket liveness and memo writes | 388 | 4 | 14 |
| Physical history and constructor result | 538 | 2 | 8 |
| Projected lambda soundness | 839 | 1 | 7 |

On the full book each checker rejected reversing membership at
`ZajSound`, byte 7,783,006. The separate build also rejected a reversal
at `ZtSound`, byte 7,520,209, and reading the loose count in place of
the free count at `ZajSound`, byte 7,783,000. These extra replays do
not increase the staged count.

The recursive synthesis stage added 38 theorems and 38 required
conclusions. Both earlier prefixes remained byte-identical. The
7,927,131-byte book used 194,744,637 of the 200,000,000 work units.
The limit and checker source were unchanged. The pinned-seed
`check.sh metatheory-book` run reproduced the book byte for byte.
The generated C for the checker and dependent kernel also matched
the frozen builds. The ordinary, sanitizer
and separately built checkers each accepted the complete book and
the six positive groups below. All three rejected the corresponding
100 proof edits and 38 conclusion edits at the expected declarations.

| Required group | Theorems | Conclusions | Refusals |
| --- | ---: | ---: | ---: |
| Guards, initialization, cache transfer and the two leaf branches | 200 | 17 | 65 |
| Lambda and depth induction | 213 | 2 | 10 |
| Terminal table and root judgment | 411 | 1 | 5 |
| Command inclusion, fixed point and branch selection | 22 | 16 | 50 |
| Physical arena and marked calls | 868 | 1 | 4 |
| Recursive program and membership | 885 | 1 | 4 |

All three checkers rejected reversed membership in the full book at
`ZakRecursive` (byte 7,927,129). The separate checker also rejected
reversing membership at `ZtSound` (byte 7,632,278) and changing the
declaration's free count to the loose count at `ZakRecursive` (byte
7,927,123). The three builds also reran the 36 existing logic and
framing controls. The staged total counts each driver case once
across the history of the book.

#### Dependent products and grouped beta reduction

The two parts of the previous book are unchanged prefixes of the new
8,045,007-byte book. The previous checker ran out of work at
`ZgProgram`, byte 7,512,528, while comparing required conclusions.
[The checker](meta.mkt) now groups up to eight uncached applications
during weak head reduction. It checks depth through the function
spine and stops at a cached prefix. Consecutive lambda binders use
the same capture-avoiding substitution as universal elimination.
The traversal accounts for skipped binders, puts the last argument
at index zero and weakens open arguments under remaining binders.
Only completed applications may be cached, subject to the original
scratch-storage restriction. Neutral heads rebuild one call at a time.

The new unit test compares groups of two through ten arguments with
successive single substitutions. It covers a cached prefix, an
outer free variable, scratch reuse and depth and work exhaustion.
Both versions passed 45 logic and framing controls, including nine
new cases for argument order, types, arity and variable capture.
On the same 7,927,131 bytes, the two instrumented builds gave the
same verdict and theorem counts. The measurements below use one
run each on this host. The work limit is still 200,000,000 units.

| Input | Reduction | Work units | Peak term vector in words | User CPU seconds |
| --- | --- | ---: | ---: | ---: |
| Through `ZakRecursive` | Single | 194,744,637 | 6,080,982 | 6.09 |
| Through `ZakRecursive` | Grouped | 85,085,241 | 3,095,424 | 3.95 |
| Through `ZalRecursive` | Grouped | 92,059,162 | 3,262,146 | 4.03 |

Ordinary, sanitizer and separately compiled checkers replayed the full
book. The six dependency groups below cover the new proofs and
conclusions. Each group passed before its edits. The 59 proof edits
and 22 goal edits each had to fail at the named declaration.

| Required group | Theorems | Conclusions | Refusals |
| --- | ---: | ---: | ---: |
| Branches, order on levels and selection | 71 | 11 | 35 |
| Family, product formation, quotation and final store | 176 | 6 | 25 |
| Depth induction and root judgment | 337 | 2 | 8 |
| Miss dispatch | 235 | 1 | 5 |
| Physical arena | 801 | 1 | 4 |
| Recursive program and membership | 912 | 1 | 4 |

Full replay also rejected a reversal of membership at `ZalRecursive`
(byte 8,045,005). The separate build rejected a reversal at
`ZtSound` (byte 7,725,330) and a change from the free count to the
loose count at `ZalRecursive` (byte 8,044,999). These repetitions are
excluded from the staged total. All eleven modes of the generated
code reader retained their output on the pinned input. The PI tests
alter the second sort call, the level test, the chosen operands and
the node result. The driver requires a refusal with no projected
output in each case. The ordinary and sanitizer builds each passed
all 218 `bad_runtime headread` controls. The separate checker also
repeated the 138 refusals from the previous recursive stage.

The pinned-seed `check.sh metatheory-book` run reproduced the new
input byte for byte. Its generated C for the kernel, code reader
and HOL checker matched the sources used for the separate tests.

#### Contextual sort reads

The book through [ZamRecursive](meta/invert-zam-recursive.goal)
contains 8,165,625 bytes. Ordinary, sanitizer and separately compiled
builds accepted the same input. The instrumented replay used 99,069,930
of the 200,000,000 work units and 3,315,972 words in the term vector.
The previous book through `ZalRecursive` is unchanged up to the end
of each of its two sections.

All three builds repeated the 45 logic and framing controls. They also
accepted the six groups below and rejected each of the 84 proof edits
and 29 changes to conclusions at the named declaration. These groups
exercise the new stage. The staged total includes earlier tests that
were run when their respective proofs were added.

| Required group | Theorems | Conclusions | Refusals |
| --- | ---: | ---: | ---: |
| Contextual rules, argument typing and atom reads | 71 | 13 | 42 |
| Product fields, opening and the identity application | 110 | 5 | 23 |
| Call inversion, trace induction and sort recovery | 128 | 7 | 31 |
| Product and lambda continuations | 243 | 2 | 9 |
| Dispatch | 285 | 1 | 4 |
| Recursive synthesis and membership | 943 | 1 | 4 |

On the full input all three builds rejected reversed membership at
`ZamRecursive` (byte 8,165,623). The separate build also rejected
reversed membership at `ZtSound` (byte 7,820,614) and substitution
of the loose count for the free count at `ZamRecursive` (byte
8,165,617). These repetitions are excluded from the table.

#### Head-cache reads and recorded calls

The book through [ZanSort](meta/invert-zan-sort.goal) has 8,210,873
bytes. Both previous sections were preserved byte for byte. The
instrumented run used 99,196,894 of 200,000,000 work units and
3,315,972 words in the term vector. Ordinary, sanitizer and separately
compiled checkers accepted the full book and the six groups below.
Each build repeated the 45 logic and framing controls and rejected
56 proof edits and 17 changes to required conclusions.

| Required group | Theorems | Conclusions | Refusals |
| --- | ---: | ---: | ---: |
| Startup, syntax preservation and the physical pointer | 58 | 3 | 13 |
| Guarded reads and trace construction | 50 | 2 | 11 |
| Entry transport, edit and publication | 17 | 3 | 18 |
| History induction and lookup | 100 | 2 | 14 |
| Recorded producer and sort evidence | 104 | 2 | 12 |
| Sort judgment in context | 184 | 1 | 5 |

On the full input each build rejected reversal of the head judgment
at `ZanSort` (byte 8,210,871). The separate checker also rejected the
use of offset six in place of five at `ZanSort` (byte 8,210,870) and
a reversal of membership at `ZamRecursive` (byte 8,200,252). These
full-input checks are excluded from the staged total.

A fresh C11 build of the pinned seed (SHA-256 of the decompressed
snapshot `5db78503a2ffc599d238c15156fbbfa27198463c48bedf70be409fdeb9986d2e`)
translated [meta.mkt](meta.mkt) by itself. Its generated C matched
the separate checker's source byte for byte. Compiling and running
that checker reproduced the verdict. The pinned-seed
`check.sh metatheory-book` run rebuilt all readers and reproduced
the entire book. The generated C for the kernel, head reader and HOL
checker matched the files used in the focused runs.

Four further controls change a definition while retaining all the
proofs and required conclusions. Each edit changes one line.
All three builds repeated the relevant groups of 128 and 100
theorems and rejected the four edits. The separate checker also
rejected each edit on the full book at the following declaration.

| Edit | Declaration | Byte |
| --- | --- | ---: |
| Read the sort payload from the entry heap | `ZamSort` | 6,567,167 |
| Substitute the input handle for the returned handle on a hit | `ZamAdvance` | 6,562,722 |
| End the producer trace before the head store | `ZanHistory` | 6,634,173 |
| Log the result handle as the input to the producer | `ZanHistory` | 6,634,173 |

#### Checking head publication and successive reads

The book through [ZaoSound](meta/invert-zao-sound.goal) has 8,293,579
bytes and used 99,752,640 work units. Extending it through
[ZapSound](meta/invert-zap-sound.goal) gives 8,313,651 bytes and
99,802,304 work units. Both retain the earlier derivations and
conclusions as separate byte prefixes. Normal, sanitizer and separately
compiled checkers replayed both books, the 45 logic and framing controls
and the following groups. The groups use the original declarations
in dependency order and the corresponding required conclusions.
Each group passed before mutation.

| Required group | Theorems | Conclusions | Refusals |
| --- | ---: | ---: | ---: |
| Induction, guard and both recursive branches | 60 | 5 | 27 |
| Array access, write and boot | 97 | 3 | 17 |
| Quiet edits, publication and reuse | 14 | 5 | 26 |
| Store, resume and direct return | 30 | 3 | 20 |
| Quotation and initial sort read | 52 | 2 | 11 |
| LET | 73 | 1 | 6 |
| Beta | 99 | 1 | 8 |
| Recursive execution | 134 | 1 | 8 |
| Frame specialization | 203 | 1 | 4 |
| Initial sort result | 212 | 1 | 5 |
| Previous calls and intervening edits | 14 | 3 | 20 |
| Sort read with earlier calls | 53 | 1 | 9 |
| Producer of the current field | 206 | 1 | 8 |
| Sort result and extended path | 213 | 1 | 7 |

All three builds rejected reversal of the final reduction in each
full book. The separate checker also rejected exchanged input and
output budgets in the entry mark and reversed semantic membership
at `ZamRecursive`. Only the grouped controls count toward the totals.

The pinned-seed `metatheory-book` command reproduced each book byte
for byte. The generated C matched the focused builds for the kernel,
the head reader and the HOL checker. Normal and sanitizer builds of
the head reader repeated its unit tests, agreed on the default mode
and ten named modes and rejected 218 changes to generated code.
These reader tests check the selected operands and command shapes.
They leave the proof of correspondence with all executions open.

Eight more controls keep all proofs and conclusions fixed and change
the execution definitions. All three builds rejected each change
in a group of 218 theorems and 29 conclusions. The separate checker
also rejected each change in the 8,313,651-byte book.

| Change | First rejecting declaration | Byte |
| --- | --- | ---: |
| Store the first field on a direct return | `ZaoRun` | 6,701,607 |
| Test the type column for quiet edits | `ZaoSilence` | 6,666,378 |
| Read the result tree at entry | `ZaoWarm` | 6,676,294 |
| Store the input handle instead of the result | `ZaoPublish` | 6,679,679 |
| Reverse LET operands | `ZaoBinding` | 6,688,506 |
| Start beta opening before the function call | `ZaoApplication` | 6,695,787 |
| Take the incoming history from the exit heap | `ZaoResume` | 6,682,227 |
| Exchange the budgets of a previous call | `ZapHistory` | 6,713,941 |

#### Checking head history during synthesis

The book through [ZaqRecursive](meta/invert-zaq-recursive.goal)
has 8,426,539 bytes. It used 108,668,639 of the 200,000,000 work
units. The earlier derivations and conclusions remain separate
byte prefixes. Running `metatheory-book` with the pinned seed reproduced
all bytes. The generated C for the dependent kernel, head reader
and HOL checker matched the focused builds. The ordinary, sanitizer
and separately compiled HOL checkers replayed the whole book, the
45 logic and framing controls and the following groups. Each group
passed on its original input. The groups overlap and retain declaration
order.

| Required group | Theorems | Conclusions | Refusals |
| --- | ---: | ---: | ---: |
| Carrying the path through child calls | 61 | 6 | 47 |
| Type stores, locals and sorts | 36 | 3 | 28 |
| Initial index and sort reads | 198 | 3 | 28 |
| PI and LAM | 189 | 2 | 28 |
| Synthesis dispatch | 264 | 1 | 10 |
| Parser and root | 101 | 3 | 24 |
| Inference, typing and membership | 978 | 1 | 10 |
| Changes to the definitions under fixed proofs and goals | 978 | 19 | 10 |

All three builds rejected the reversed membership claim on the full
book at `ZaqRecursive` (byte 8,426,537). The separate checker also
rejected swapping the root mark's budgets there and reversing the
earlier claim at `ZamRecursive` (byte 8,366,053). These repetitions
are excluded from the count. The following ten rows locate the
definition changes on the full book in the separate build.

| Change | First rejecting declaration | Byte |
| --- | --- | ---: |
| Give a child the path at its exit | `ZaqPromote` | 6,727,736 |
| Reverse the quiet edit | `ZaqQuiet` | 6,727,066 |
| Take the input tree after the sort read | `ZaqEnter` | 6,729,943 |
| Reuse the parent depth on a miss | `ZaqStep` | 6,732,840 |
| Require only the entry path in the paired result | `ZaqTravel` | 6,736,403 |
| Exchange the key and value of a type store | `ZaqStore` | 6,743,703 |
| Reverse the SORT allocation | `ZaqRaise` | 6,747,836 |
| Exchange the budgets for the PI body read | `ZaqBinder` | 6,764,566 |
| Reverse the LAM closing edits | `ZaqLambda` | 6,778,058 |
| Test visibility after the head call | `ZaqSort` | 6,741,295 |

#### Checking constructor edits on the physical heap

The 8,547,298-byte book through [ZarRecursive](meta/invert-zar-recursive.goal)
used 117,751,349 of the 200,000,000 work units. The earlier proof and
conclusion streams are exact prefixes. The compiler snapshot changed
during this stage. The earlier and replacement builds both checked the
full book. The replacement snapshot had SHA-256
`9d6f0b95131026b4b02c4c0898e8afd745702284d11c7770291900040fd5c129`
for the uncompressed seed. With this snapshot the generated C differed
from the earlier build. The dependent kernel, head reader and HOL
checker matched fresh translations using the same snapshot.
The pinned-seed `metatheory-book` run reproduced every byte of the book.
The nine generated-code readers passed their unit tests in both
ordinary and sanitizer builds. Their projected files agreed. Both
builds rejected all 651 existing `bad_runtime` inputs, including
218 on the default head reader. These cases check the readers on
the new translation and are already included in the staged counts.

The rebuilt production checker also passed `check.sh dependent` in
both builds. Each checked 1,506 theorems, 708 definitions and 35
conclusions, exercised the input limit and rejected 15 plain streams
and 68 certificates. An ordinary `check.sh native` run using the same
snapshot checked the pinned norm export and its expected statement,
then replayed the joint input. It checked 1,540 inductive blocks,
116,712 declaration bodies and 49 required conclusions, including
both all-prime laws. The joint input added 2,757 native declarations.
These are regression checks on specific inputs. The implication from
acceptance to semantic validity for arbitrary input is still open.

With that seed, ordinary, sanitizer and separately compiled checkers
ran their unit tests, replayed the book, repeated the 45 logic and
framing controls and rejected all 285 changes below. Each overlapping
group passed before mutation. The separate build used the same
Makoto HOL checker compiled at a different optimization level.

| Required group | Theorems | Conclusions | Refusals |
| --- | ---: | ---: | ---: |
| Frame, address separation and counter | 39 | 3 | 28 |
| Hit, insertion and transfer | 79 | 3 | 26 |
| Constructor from bucket history | 438 | 1 | 10 |
| Replacement under any constructor tag | 8 | 4 | 21 |
| Constructors, fresh calls and both caches | 41 | 7 | 39 |
| Head calls, paths, sort reads and type save | 210 | 6 | 50 |
| Opening and closing histories | 32 | 4 | 22 |
| Guarded local and selected result | 23 | 3 | 19 |
| PI and LAM | 47 | 2 | 28 |
| Synthesis dispatch | 48 | 1 | 11 |
| Inference, independent typing and membership | 1,017 | 1 | 18 |
| Changes to definitions under fixed proofs and goals | 1,017 | 35 | 13 |

On the full book all three builds rejected reversed membership at
`ZarRecursive` (byte 8,547,296). The separate checker rejected swapped
root budgets there and reversed membership at `ZaqRecursive` (byte
8,521,219). It repeated the following definition controls on the full
book. These repeated tests do not increase the staged count.

| Change | First rejecting declaration | Byte |
| --- | --- | ---: |
| Reverse the constructor edit | `ZarGuard` | 6,827,600 |
| Exchange the two heap guards | `ZarStart` | 6,846,850 |
| Exchange the constructor operands | `ZarStep` | 6,848,287 |
| Reverse the head history | `ZarMove` | 6,850,170 |
| Read offset six for the head cache | `ZarHead` | 6,858,456 |
| Exchange the LET replacement operands | `ZarHead` | 6,859,593 |
| Read the lambda body before the function call | `ZarHead` | 6,861,127 |
| Use the initial guard at the end of the path | `ZarReads` | 6,864,759 |
| Use the entry guard for a returned node | `ZarAfter` | 6,870,953 |
| Exchange the PI opening budgets | `ZarBinder` | 6,879,146 |
| Exchange the fresh call budgets | `ZarBinder` | 6,880,804 |
| Exchange the domain and body type in closing | `ZarLambda` | 6,885,780 |
| Inspect the type memo in the exit heap | `ZarDispatch` | 6,893,283 |

#### Checking type-cache preparation

The 8,643,328-byte book through [ZasRecursive](meta/invert-zas-recursive.goal)
used 118,280,784 of the 200,000,000 work units. The previous proofs and
conclusions remain exact prefixes. The pinned compiler regenerated the
same book with `metatheory-book`. Normal, sanitizer and separately
compiled checkers accepted the whole book. Each passed the 45 logic
and framing controls and rejected the following changes on overlapping
groups in driver order.

| Group | Theorems | Conclusions | Refusals |
| --- | ---: | ---: | ---: |
| Live head targets | 46 | 5 | 23 |
| Bounded stores and updates | 90 | 4 | 33 |
| Physical history and cache hits | 75 | 2 | 14 |
| Prefix and resumed store | 20 | 3 | 21 |
| LET and beta | 46 | 2 | 26 |
| Head induction | 80 | 1 | 13 |
| Sort reads and composition | 21 | 3 | 35 |
| Counter and fresh node | 39 | 1 | 15 |
| PI and LAM | 9 | 2 | 25 |
| Dispatch | 10 | 1 | 8 |
| Recursive synthesis | 1,042 | 1 | 19 |
| Definitions with fixed proofs and claims | 1,042 | 25 | 10 |

All three rejected reversed membership on the full input at
`ZasRecursive` (byte 8,643,326). The separate checker also rejected
swapped root budgets there and repeated the ten definition changes
on the full input. These include reading the type column in place of
the head column, changing the heap at which liveness is required,
and changing the operand at the PI body sort site.

#### Checking syntax at constructor returns

The 8,705,797-byte book through [ZatRecursive](meta/invert-zat-recursive.goal)
used 118,853,871 of the 200,000,000 work units. Both streams through
`ZasRecursive` remain exact prefixes. Normal, sanitizer and separate
builds accepted the full book and passed the 45 logic and framing
controls. All three rejected the following 108 changes on overlapping
groups. Each group first passed with its original input.

| Group | Theorems | Conclusions | Refusals |
| --- | ---: | ---: | ---: |
| Bucket lookup, insertion and transfer | 80 | 2 | 25 |
| Guarded logical constructors | 439 | 1 | 10 |
| Site, selected sort and successor | 6 | 3 | 23 |
| PI and LAM | 5 | 2 | 20 |
| Dispatch | 8 | 1 | 10 |
| Recursive synthesis | 1,052 | 1 | 14 |
| Definitions with fixed proofs and claims | 1,052 | 10 | 6 |

On the full book all three rejected reversed membership at
`ZatRecursive` (byte 8,705,795). The separate build also refused
swapped root budgets there and reversed membership at `ZasRecursive`
(byte 8,692,482). It repeated the definition changes with these results.

| Change | First rejecting declaration | Byte |
| --- | --- | ---: |
| Use the input heap for the returned row | `ZatGuard` | 6,987,144 |
| Guard the sort exit instead of the entry | `ZatStart` | 6,997,450 |
| Drop the successor from the quoted level | `ZatRaise` | 7,001,366 |
| Read the domain type at the PI body site | `ZatBinder` | 7,007,551 |
| Exchange the LAM sort heaps | `ZatLambda` | 7,012,621 |
| Inspect the memo at the exit | `ZatDispatch` | 7,018,725 |

#### Checking binder visibility

The 8,785,893-byte book through [ZauRecursive](meta/invert-zau-recursive.goal)
used 119,430,072 of the 200,000,000 work units. Both streams through
`ZatRecursive` remain exact prefixes. The book driver reproduced both
streams and the framed book using the compiled readers from the
`ZatRecursive` run. Rebuilding the standalone checker from the pinned
seed reproduced its C source. Normal, sanitizer and separate
builds accepted the full book and passed the 45 logic and framing
controls. All three rejected the following 139 changes. Each group
first passed with the original input. The groups overlap.

| Group | Theorems | Conclusions | Refusals |
| --- | ---: | ---: | ---: |
| Saves, leaves and sorts | 38 | 3 | 22 |
| Domain, body and final write | 51 | 3 | 25 |
| PI and LAM | 65 | 2 | 35 |
| Branch step | 87 | 1 | 13 |
| Depth induction and dispatch | 60 | 2 | 22 |
| Recursive synthesis | 1,064 | 1 | 15 |
| Definitions with fixed proofs and claims | 1,064 | 12 | 7 |

On the full book all three rejected reversed membership at
`ZauRecursive` (byte 8,785,891). The separate build also refused
swapped root budgets there and reversed membership at `ZatRecursive`
(byte 8,769,465). It repeated the seven definition changes on the
full input.

| Change | First rejecting declaration | Byte |
| --- | --- | ---: |
| Require a natural budget in place of the depth | `ZauBinder` | 7,049,952 |
| Test visibility in the output heap | `ZauBody` | 7,038,642 |
| Exchange the LAM sort heaps | `ZauLambda` | 7,060,381 |
| Read the domain type at the PI body sort site | `ZauBinder` | 7,050,103 |
| Inspect the memo at the exit | `ZauStep` | 7,072,375 |
| Exchange branch budgets | `ZauStep` | 7,075,095 |
| Retain the parent depth in the recursive call | `ZauStep` | 7,075,118 |

#### Checking operand visibility

The 8,875,253-byte book through [ZavRecursive](meta/invert-zav-recursive.goal)
used 120,238,975 of the 200,000,000 work units. The book driver
reproduced the derivations, conclusions and framed input using
the same compiled readers as the preceding stage. Both streams
through `ZauRecursive` remain exact prefixes. Rebuilding the standalone
checker from the pinned seed reproduced its C source and accepted
the full book.

Normal, sanitizer and separate builds accepted the book and passed
the 45 logic and framing controls. All three rejected the following
199 changes on seven overlapping groups. Each group passed before
the changes. Each refusal required exit status 1 and a diagnostic
naming the expected declaration.

| Group | Theorems | Conclusions | Refusals |
| --- | ---: | ---: | ---: |
| Lambda exit, bounds and paired reads | 71 | 8 | 53 |
| Logical history and LOCAL type | 436 | 3 | 25 |
| Opening | 40 | 4 | 34 |
| Fresh, body, PI and LAM | 66 | 4 | 38 |
| Dispatch | 130 | 1 | 16 |
| Recursive synthesis | 1,086 | 1 | 19 |
| Definitions with fixed proofs and claims | 138 | 9 | 14 |

All three builds rejected reversed membership on the full input at
`ZavRecursive` (byte 8,875,251). The separate build rejected swapped
root budgets there and reversed membership at `ZauRecursive` (byte
8,858,799). It also repeated the 14 changes to six definitions on
the full input.

| Changes | First rejecting declaration | Byte |
| --- | --- | ---: |
| Substitute the tag or either operand in a read | `ZavFetch` | 7,103,713 |
| Drop the upper bound on the second operand | `ZavFetch` | 7,103,707 |
| Duplicate the opening input | `ZavOpenStep` | 7,122,344 |
| Test the opening result at the entry | `ZavOpenStep` | 7,123,567 |
| Change the PI child mark or syntax heaps | `ZavBinder` | 7,135,803 |
| Change the LAM child mark or syntax heaps | `ZavLambda` | 7,141,251 |
| Exchange the branch guards | `ZavStep` | 7,148,892 |
| Read the exit memo | `ZavStep` | 7,148,921 |
| Exchange the branch budgets | `ZavStep` | 7,148,926 |
| Use the LOCAL serial as its type | `ZavStep` | 7,151,559 |

#### Checking synthesis and replacement guards

The book through [ZawRecursive](meta/invert-zaw-recursive.goal) has
8,999,751 bytes and used 121,017,052 of 200,000,000 work units. The
book through [ZaxRecursive](meta/invert-zax-recursive.goal) has
9,044,661 bytes and used 121,364,119 units. Both streams at each
stage extend the preceding derivations and required conclusions byte
for byte. The book driver regenerated both inputs with the same
compiled readers. Rebuilding the standalone checker from the pinned
seed reproduced its C source. That build also accepted both books.

The ordinary, separate and sanitizer builds checked each full book
and the 45 logic and framing cases. The following groups overlap.
Each original input passed before mutation. A changed input had
to exit with status 1 and name the expected declaration. The tests
include changes to the depth, cache column, returned handle, heap
order, fresh call, child arguments and the root typing judgments.

| Stage and group | Theorems | Conclusions | Refusals |
| --- | ---: | ---: | ---: |
| Sort inputs, type pointer liveness | 73 | 7 | 51 |
| Operand reads | 35 | 3 | 23 |
| Head reduction | 93 | 6 | 52 |
| Type store and cache hit | 75 | 4 | 32 |
| SORT and LOCAL | 41 | 2 | 23 |
| Sort and body | 67 | 5 | 32 |
| PI and LAM tails | 57 | 2 | 28 |
| Synthesis induction | 133 | 2 | 33 |
| Binder sites | 6 | 2 | 35 |
| Dispatch | 24 | 1 | 20 |
| Physical heap result | 667 | 1 | 18 |
| Recursive synthesis | 1,122 | 1 | 15 |
| Definitions with fixed proofs and claims | 1,122 | 36 | 34 |
| Replacement guards, depth | 23 | 1 | 6 |
| LET and beta | 27 | 2 | 17 |
| Head callbacks | 48 | 1 | 11 |
| Strong head result | 587 | 1 | 8 |
| Recursive synthesis | 1,129 | 1 | 8 |
| Definitions with fixed proofs and claims | 48 | 1 | 6 |

On each full input all three builds refused reversed membership
at its last claim. The separate build also rejected exchanged
root budgets there, reversed membership at the preceding claim,
and all changes to definitions. In the second stage changing the
head memo read from offset five to six must fail at `ZaxHead`.
The test spells out the successor of `FxFive` so it remains
well-formed in the shorter group.

| Book | Last claim, byte | Preceding claim, byte | Definition changes |
| --- | ---: | ---: | ---: |
| `ZawRecursive` | 8,999,749 | 8,973,912 | 34 across 13 definitions |
| `ZaxRecursive` | 9,044,659 | 9,035,659 | 6 across 3 definitions |

These runs cover the 452 additions. The earlier refusal counts
are cumulative across the stages.

#### Checking the exit history

The [book through ZayRecursive](meta/invert-zay-recursive.goal)
has 9,142,082 bytes. Instrumented replay used 121,960,914 of the
200,000,000 work units. The book driver reproduced both streams,
including byte-identical prefixes through `ZaxRecursive`. Removing
only the exit history premise and renaming the preceding theorem
reproduces the new required conclusion. The independently built
checker and the checker rebuilt from the pinned seed accepted the
same input as the ordinary and sanitizer builds.

The ordinary, separate and sanitizer builds checked the 45 logic
and framing cases and the following 126 changes. The groups overlap.
Each group passed before mutation. Each changed input had to fail
with status 1 at the expected declaration.

| Group | Theorems | Conclusions | Refusals |
| --- | ---: | ---: | ---: |
| Descriptor length | 7 | 1 | 5 |
| Sentinel, tag range and decoding | 113 | 5 | 18 |
| Head write | 21 | 1 | 8 |
| Memo and binder steps | 88 | 6 | 24 |
| Head history | 92 | 2 | 10 |
| PI and LAM tails | 50 | 2 | 18 |
| Synthesis history | 130 | 2 | 16 |
| Physical history | 699 | 1 | 10 |
| Recursive synthesis | 1,157 | 1 | 8 |
| Definitions with fixed proofs and claims | 176 | 11 | 9 |

All three builds rejected reversed membership at `ZayRecursive`
(byte 9,142,080) on the full book. The separate build also rejected
swapped root budgets, reversed membership at `ZaxRecursive`
(byte 9,123,042) and all nine changes to the four new definitions.

#### Checking constructor trees and primitive sequences

The two books preserve every earlier derivation and required conclusion
byte for byte in their respective streams. Both the driver and independent
assembly produced the same framed bytes. The work limit stayed at
200,000,000 units.

| Last claim | Input bytes | Work used | New theorems | New definitions |
| --- | ---: | ---: | ---: | ---: |
| [ZazRecursive](meta/invert-zaz-recursive.goal) | 9,245,670 | 122,523,753 | 31 | 8 |
| [ZbaFirst](meta/invert-zba-first.goal) | 9,293,991 | 122,951,583 | 9 | 2 |

The ordinary, separately compiled and sanitizer builds checked each
full book. A standalone checker rebuilt from the pinned seed agreed.
The first three builds also checked 45 logic and framing cases and
the following changes to accepted groups of derivations and claims.
The groups share dependencies. Each refusal had to return status 1
and identify the expected declaration.

| Group | Theorems | Required conclusions | Refusals |
| --- | ---: | ---: | ---: |
| Initial bucket cells | 27 | 1 | 8 |
| Tag width | 25 | 1 | 8 |
| Logical calls | 293 | 1 | 10 |
| Transport between heaps | 4 | 1 | 12 |
| Fresh counter | 354 | 1 | 12 |
| Copy, update and search | 8 | 4 | 12 |
| Insertion history | 12 | 4 | 12 |
| Search and insertion steps | 15 | 4 | 21 |
| Tag classes | 34 | 3 | 16 |
| Constructor guards | 36 | 2 | 16 |
| Parser state | 12 | 2 | 12 |
| Parser induction | 40 | 1 | 12 |
| Parse constructors | 2 | 2 | 14 |
| Entry history | 548 | 1 | 12 |
| Counter and free-variable bound | 16 | 1 | 8 |
| Physical read | 61 | 1 | 10 |
| Typing and membership | 1,197 | 1 | 11 |
| Parser definitions | 51 | 12 | 35 |
| Parsing from an existing history | 42 | 1 | 16 |
| One primitive type | 10 | 1 | 12 |
| Sequence induction | 23 | 3 | 15 |
| Primitive index | 17 | 1 | 9 |
| Rule count | 3 | 1 | 4 |
| Startup | 705 | 1 | 9 |
| Following parse | 737 | 1 | 11 |
| Sequence and telescope definitions | 24 | 4 | 13 |

All three builds rejected reversed membership at `ZazRecursive`
on both full books. On the first book, the separate checker
also rejected reversed membership at `ZayRecursive`, swapped
root budgets and all 35 definition changes. On the second, it
rejected an off-by-one rule lookup, swapped parser budgets and
all 13 definition changes. The regression checks for the production
kernels reported above are from the preceding stage. The Makoto
sources and native inputs matched that snapshot.

#### Checking rule access and the startup reader

Each book extended the preceding derivation and claim streams
byte for byte. Assembly by the projection driver and separate assembly
from the preceding book agreed, including the NUL separator. All
three stages kept the 200,000,000-unit limit. The vector stage also
introduced three type aliases. No stage added a primitive assumption
to the HOL checker.

| Last claim | Input bytes | Work used | New theorems | New definitions |
| --- | ---: | ---: | ---: | ---: |
| [ZbbFirst](meta/invert-zbb-first.goal) | 9,423,204 | 123,751,980 | 27 | 12 |
| [ZbcFirst](meta/invert-zbc-first.goal) | 9,464,499 | 123,968,415 | 13 | 5 |
| [ZbdFirst](meta/invert-zbd-first.goal) | 9,507,876 | 124,113,586 | 19 | 4 |

The ordinary build, a separate compilation of the HOL checker and
the sanitizer build replayed each full book. The standalone checker
rebuilt from the pinned seed gave the same verdict. The three builds
also ran 45 logic and framing controls at each stage. Each group
below first accepted its own derivations and conclusions. The checks
then required status 1 and the expected declaration for each change.
Groups share dependencies. Earlier refusal tests
ran at their respective stages.

| Group | Theorems | Conclusions | Refusals |
| --- | ---: | ---: | ---: |
| Common save | 36 | 1 | 9 |
| PRIM | 48 | 2 | 14 |
| Binder children and tails | 83 | 3 | 27 |
| Earlier cases | 70 | 2 | 18 |
| APP | 63 | 3 | 22 |
| Comparison | 54 | 1 | 11 |
| LET | 60 | 2 | 14 |
| Selection | 11 | 2 | 13 |
| Recursive layer | 25 | 2 | 10 |
| Case split | 119 | 2 | 14 |
| Synthesis induction | 156 | 1 | 11 |
| Next telescope | 10 | 1 | 10 |
| Sequence with changing length | 24 | 3 | 17 |
| Synthesis definitions | 140 | 19 | 56 |
| Startup | 717 | 1 | 9 |
| Synthesis after startup | 747 | 1 | 12 |
| Prefix read | 4 | 1 | 6 |
| Transfer across buffers | 21 | 4 | 15 |
| Telescope stability | 22 | 1 | 6 |
| Vector induction | 27 | 3 | 17 |
| Eleven calls | 5 | 2 | 16 |
| Registration | 47 | 1 | 6 |
| Vector definitions | 46 | 7 | 20 |
| Synthesis after registration | 764 | 1 | 10 |
| Leaf and branch calls | 2 | 2 | 14 |
| Fixed names and numbers | 5 | 3 | 13 |
| Local lookup | 6 | 1 | 9 |
| Atom dispatch | 12 | 2 | 11 |
| Reader binders | 5 | 2 | 17 |
| Application loop | 2 | 1 | 10 |
| Reader induction | 21 | 4 | 16 |
| Literal cursor and stack | 23 | 2 | 12 |
| Reader link | 24 | 1 | 8 |
| Reader definitions | 24 | 12 | 25 |
| First type after the eleven literals | 784 | 1 | 12 |

The three builds rejected reversed membership at `ZazRecursive`
on every full book. The separate build also rejected 101 changes
to the 21 new definitions on their respective full books. It
rejected an off-by-one PRIM index and exchanged parse budgets
in each of the three last claims. The independent compilation is
a second build of [meta.mkt](meta.mkt), so its logic and implementation
remain in the trusted boundary.

At the reader stage, `check.sh dependent` rebuilt the production
checker with the pinned seed. It checked 1,506 theorems, 708
definitions and 35 required conclusions. It rejected 15 invalid
plain streams and 68 invalid certificates. The production joint
replay recorded above used the same Makoto sources and native
library at an earlier stage.

#### Checking the free-local field

The book ending at [ZbeFirst](meta/invert-zbe-first.goal) adds 19
theorems, 19 required conclusions and six definitions. The driver
assembled the same 9,601,743 bytes as appending the new proofs and
goals to the two streams from the reader stage. The profiled checker
used 124,937,168 of 200,000,000 work units. The ordinary, separately
compiled, sanitizer and pinned-seed builds agreed on the full book.

The first three builds each ran the 45 logic and framing controls
and rejected the following 223 changes in groups. Each group first
passed replay of its unmodified input. Counts overlap across groups.

| Group | Theorems | Conclusions | Refusals |
| --- | ---: | ---: | ---: |
| Occurrence bound | 1 | 1 | 4 |
| Returned fields | 54 | 1 | 17 |
| Leaves and forks | 31 | 2 | 13 |
| Binary constructor | 36 | 1 | 10 |
| Logical bound and prefix | 17 | 2 | 13 |
| Physical field | 45 | 1 | 12 |
| Visible terms | 10 | 1 | 5 |
| Logical node | 39 | 1 | 7 |
| Physical node | 3 | 1 | 12 |
| Constructor step | 14 | 1 | 8 |
| Parsing | 47 | 1 | 10 |
| Next rule | 12 | 1 | 12 |
| Rule table | 23 | 1 | 16 |
| Final heap | 12 | 1 | 15 |
| Startup | 740 | 1 | 14 |
| Body parse | 14 | 1 | 15 |
| First declaration | 777 | 1 | 16 |
| Definitions | 93 | 8 | 24 |

All three rejected reversed membership at `ZazRecursive` on the
full book. The separate checker also rejected reading offset three
in place of four and exchanging the body parse budgets at
`ZbeFirst`. It rejected all 24 definition changes on the full book
at the expected theorems. The production sources and native inputs
match the reader stage. The dependent and joint runs reported above
are earlier checks.

#### Checking the sealed row

[ZbfFirst](meta/invert-zbf-first.goal) ends a 9,674,276-byte book
with 11 more theorems, 11 required conclusions and five definitions.
The profiled checker used 125,584,882 of 200,000,000 work units.
The previous proof and conclusion streams are exact prefixes.
The driver and a separate assembly agreed byte for byte. The ordinary,
separately compiled, sanitizer and pinned-seed builds accepted the book.

The first three builds repeated the 45 logic and framing controls.
Each also accepted the unmodified groups below and rejected the 157
changes at the expected declarations. The groups share dependencies.

| Group | Theorems | Conclusions | Refusals |
| --- | ---: | ---: | ---: |
| Checking and table preservation | 13 | 2 | 20 |
| Replaying the increment | 27 | 1 | 14 |
| SEALED syntax | 28 | 1 | 13 |
| Constructor inputs | 27 | 1 | 12 |
| Three physical fields | 36 | 1 | 14 |
| Transport of the atom | 29 | 1 | 9 |
| The fresh call | 81 | 1 | 14 |
| Heap and synthesis facts | 726 | 1 | 11 |
| Checking followed by sealing | 14 | 1 | 14 |
| First theorem | 790 | 1 | 17 |
| Definitions | 84 | 5 | 19 |

All three rejected reversed membership at `ZazRecursive` on the
full book. The separate build rejected all 19 definition changes,
the old counter in place of its successor and the proof body in
place of the declared type in the sealed row. The production
regression runs are the earlier runs described above.

#### Checking name lookup

[ZbgFirst](meta/invert-zbg-first.goal) adds 26 theorems, 26
required conclusions and seven definitions. The 9,762,235-byte book
used 125,905,902 of 200,000,000 work units in the profiled build.
The ordinary, separately compiled and sanitizer builds accepted
the full book. The pinned seed regenerated the same checker source
and book. The previous derivations and conclusions are exact prefixes.

The three builds each repeated the 45 logic and framing controls,
accepted each unmodified group and rejected the following 252 changes.
Groups share dependencies. Counts include the cases that change the
name bounds, reuse a stale vector, advance the wrong cursor or read
the flag instead of the handle.

| Group | Theorems | Conclusions | Refusals |
| --- | ---: | ---: | ---: |
| Balanced parses | 6 | 3 | 17 |
| Restoring the name table | 60 | 1 | 15 |
| Append and overwrite | 44 | 2 | 20 |
| Finding a spelling | 18 | 1 | 14 |
| Inverting a hit | 35 | 1 | 13 |
| Bounds across parsing | 95 | 1 | 12 |
| Projecting the arena calls | 4 | 4 | 15 |
| Registration | 106 | 1 | 9 |
| Active row | 97 | 2 | 12 |
| Declaration command | 117 | 1 | 14 |
| Query projection | 1 | 1 | 9 |
| Selecting the global | 48 | 2 | 15 |
| Reading the returned vector | 129 | 1 | 17 |
| Request sequences | 132 | 3 | 13 |
| Handle transport | 142 | 1 | 10 |
| First declaration and subsequent queries | 916 | 1 | 19 |
| Definitions | 162 | 25 | 28 |

All three rejected reversed membership at `ZazRecursive` on the full
book. The separate build also rejected all 28 definition changes and
two changed `ZbgFirst` conclusions on the full book. The latter use
the old serial or substitute the proof body for its declared type.

#### Checking global reuse

[ZbhFirst](meta/invert-zbh-first.goal) adds 22 theorems, 22
required conclusions and five definitions. The 9,847,616-byte book
used 126,284,534 of 200,000,000 work units in the profiled build.
The preceding derivations and conclusions remain exact prefixes.
The ordinary, separately compiled, sanitizer and pinned-seed builds
accepted the book. Independent assembly and the driver produced
identical bytes.

The first three builds each repeated the 45 logic and framing
controls. Each accepted the following unmodified groups and rejected
the 191 changes at the expected declarations. The tests change the
returned global, the arena or budget on a direct return, the heap
used to read the free field and the direction of prefix preservation.

| Group | Theorems | Conclusions | Refusals |
| --- | ---: | ---: | ---: |
| Direct return and allocation | 4 | 4 | 12 |
| Preserving the global row | 88 | 3 | 19 |
| Lookup | 14 | 1 | 12 |
| Atom alternatives | 19 | 2 | 11 |
| Atom parse | 22 | 1 | 7 |
| Application loop | 88 | 1 | 10 |
| Binder arms | 103 | 2 | 15 |
| Combining parser rules | 119 | 3 | 12 |
| Projecting a call | 120 | 1 | 9 |
| Closure and visibility | 48 | 1 | 14 |
| Request and parse endpoints | 121 | 1 | 11 |
| Physical free fields | 552 | 1 | 16 |
| First theorem and next request | 937 | 1 | 23 |
| Definitions | 123 | 19 | 20 |

The same full-book membership, serial and payload controls were
repeated with the final two aimed at `ZbhFirst`. The separate build
also rejected all 20 definition changes on the full book. The
dependent and joint production runs described above are earlier
regression checks. The two new stages change proof inputs and tests.

#### Checking the query proof

[ZbiFirst](meta/invert-zbi-first.goal) adds ten theorems and ten
required conclusions. The 9,945,480-byte book used 127,271,035 of
200,000,000 work units in the profiled build. The earlier derivations
and conclusions are exact prefixes. The ordinary, separately compiled,
sanitizer and pinned-seed builds accepted the book. Independent
assembly and the driver produced the same bytes.

The first three builds each repeated the 45 logic and framing
controls. Each accepted the unmodified groups and rejected all 152
changes at the expected declarations. The groups share dependencies.

| Group | Theorems | Conclusions | Refusals |
| --- | ---: | ---: | ---: |
| Parse history | 47 | 1 | 14 |
| Value synthesis | 73 | 1 | 13 |
| Heap facts | 721 | 1 | 19 |
| Sort and comparison | 13 | 1 | 26 |
| Payload reads | 33 | 2 | 14 |
| Cache hit and miss | 53 | 1 | 11 |
| Initial rule table and type | 875 | 1 | 14 |
| Selected value and final heap | 40 | 1 | 16 |
| First theorem and checked request | 948 | 1 | 25 |

All three rejected reversed membership at `ZazRecursive` on the full
book. The separate build also rejected a cache read from the earlier
parse heap and the body substituted for the declared type in the
later payload. Both failed at `ZbiFirst`.

The production dependent regression used the same frozen kernel
sources. It replayed 1,506 theorems, 708 definitions and 35 requested
conclusions, rejected 15 invalid plain streams and 68 invalid
certificates, and passed the entry-point checks. A separate plain
input exercise used the generated translation unit read by the
metatheory driver. It accepted four valid streams and rejected three
invalid ones. The streams included repeated requests, a local binder
shadowing the global, a reference to the global in a requested type,
a wrong type and an unknown name.

For example, this stream exercises the shadowing and reuse cases.

```sh
sample=$(mktemp)
cat >"$sample" <<'PROOF'
(thm identity (Pi P Prop p P P) (fn P Prop p P p))
(check identity (Pi identity Prop (-> identity identity)))
(check identity (let ignored identity (Pi Q Prop (-> Q Q))))
(check identity (Pi Q Prop (-> Q Q)))
PROOF
PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh kernel "$sample"
```

The reference inside the `let` can trigger recursive synthesis of a
sealed value. The production test exercises more cases than the
theorem covers.

The frozen production build also passed `check.sh native` with the
pinned `norm.ndjson`. It checked 1,540 inductive blocks and 116,712
declaration bodies. Joint replay included 2,757 native declarations
and 49 required conclusions. The output matched the earlier run.
These checks exercise production acceptance. The implication from
acceptance to semantic validity remains open.

#### Checking the sealed cache

[ZbjFirst](meta/invert-zbj-first.goal) adds 32 theorems with 32
required conclusions. The 10,057,048-byte book used 128,011,903 of
200,000,000 work units in the profiled checker. All prior derivations
and claims remain exact prefixes. The driver and the rebuild from
the pinned seed produced identical input.

The ordinary, separate and sanitizer builds accepted the book,
repeated the 45 logic and framing controls, and rejected 170 proof
changes, 77 changed conclusions and 20 definition changes in the
focused groups. The group for the final result used 975 theorems.
All three rejected reversed membership at `ZazRecursive` in the full
book. The separate build repeated all 20 definition changes there
and rejected both substituting the body for the declared type in the
comparison and equating the answer to the body at `ZbjFirst`.

#### Checking the write history

[ZbkFirst](meta/invert-zbk-first.goal) adds 32 theorems and 32
required conclusions. The 10,213,911-byte book used 129,491,273
of 200,000,000 work units in the profiled checker. The derivations
and claims through `ZbjFirst` are exact prefixes. Rebuilding from
the pinned seed and assembling with the driver reproduced the input.

The ordinary, separately built and sanitizer checkers accepted
the full book. Each ran 45 logic and framing controls and 330
changes in the focused groups. These included 223 proof changes,
92 changed claims and 15 altered definitions. The combined result
used a group of 1,011 theorems. The groups share dependencies.

All three builds rejected reversed membership at `ZazRecursive`.
On the full book the separate checker also rejected each definition
change and two substitutions of the body for its type at `ZbkFirst`.
One changes the returned handle and the other changes the second
operand of the successful comparison.

#### Checking recursive references

[ZblFirst](meta/invert-zbl-first.goal) adds 15 theorems with
15 required conclusions. The 10,325,881-byte book used 130,657,046
of 200,000,000 work units. The previous derivations and conclusions
are exact prefixes. The pinned-seed rebuild reproduced the input.

The ordinary, separate and sanitizer builds accepted the entire book.
Each replayed 45 logic and framing controls and rejected 124 proof
changes, 50 changed conclusions and three definition changes in the
focused groups. The final group used 1,013 theorems. All three
builds rejected reversed membership at `ZazRecursive`. The separate
build rejected the three changes of the recursive dispatcher on the
full book and both body substitutions at `ZblFirst`.

The [production regressions](../../examples/learn-reciprocity/kernel-test.sh)
exercise a nested reference, two references and a shadowing binder
in both plain and framed inputs. Each successful stream checks three
requests. Appending a wrong requested type, a missing name, an
ill-typed unused binding or a term in place of a type rejects the
whole stream. This stage rejected 19 plain streams and 72
certificates. These tests also cover production behavior outside
the projected proof.

#### Checking the recursor proofs

The natural number and decoder stages each added 25 theorems with
25 required conclusions. The ordinary, separately compiled and sanitizer
builds checked both complete books. Each build also reran the 45 logic
and framing controls at each stage. The checker used 132,260,507 and
133,375,927 of 200,000,000 work units respectively. Rebuilding from
the pinned seed reproduced both inputs, 10,451,264 and 10,549,190
bytes. Each stage retains the previous derivations and conclusions
as exact prefixes.

The three builds each rejected 274 and 267 changes in the focused
groups. The separate build also rejected all 57 and 17 definition
edits on the respective complete books. It rejected a different
comparison target and result in `ZbmFirst`. In `ZbnPhysical` it
rejected reversed membership and reading the returned handle in
the input heap. All three builds rejected reversed membership at
`ZazRecursive`.

The reader controls include three invalid invocations and eight
unrecognised inputs, all with empty output. Four more edits change
a bound index, the final product, the motive universe or the literal.
The tests compare the emitted calls to the expected change and
require refusal at `ZbmRecBuild` when replacing just that fragment.
The separate syntax projection stays intact in those tests.

The [reread proof](#rereading-a-recursor-type) adds 13 theorems
and 13 required conclusions. The 10,600,199-byte book used
133,685,247 of 200,000,000 work units. Each build checked the
complete book and the 45 logic and framing controls. Each rejected
87 changed proofs, 44 changed conclusions and 14 definition changes
in the focused groups. The separate build also rejected all 14
definition changes on the full input, a reversal of membership and
substitution of the root for the second answer at `ZboPhysical`.
The complete book retains the earlier derivations and conclusions as
exact prefixes. A fresh build from the pinned seed and a new run
of the source and generated C readers reproduced all 10,600,199 bytes.

The [dependent tests](../../examples/learn-reciprocity/kernel-test.sh)
now exercise `ind` and `rec` twice each, with an unrelated allocation
between uses. Both plain and certificate modes accept the same five
checks and reject five changes at the expected request. The changes
swap the motive levels, change the hypothesis or use the previous
index instead of its successor. These are behavioral checks. They
do not observe which cache path ran. At this stage the suite rejected
24 plain streams and 77 certificates.

The [registration and cache proof](#tracking-recursor-writes-through-registration)
adds 31 theorems and 31 required conclusions. Regeneration from the
pinned seed reproduced all 10,760,841 bytes, with the previous
derivations and conclusions as exact prefixes. The checker used
134,616,181 of 200,000,000 work units. The ordinary, separately
compiled and sanitizer builds each checked the full book, the
45 logic and framing controls and 400 new focused refusals. These
cover 264 proof changes, 112 conclusion changes and 24 definition
changes. The separate build also rejected all 24 definition changes
on the full input. It rejected switching the two sides of membership
and reading the return value in the entry heap at `ZbpChecked`.
All three builds rejected reversed membership at `ZazRecursive`.

The [named recursor proof](#typing-the-named-recursors) adds
35 theorems and 35 required conclusions. The 10,831,057-byte book
used 134,932,570 of 200,000,000 work units and preserves both earlier
prefixes. The ordinary, separately compiled and sanitizer builds
each checked the full book, the 45 logic and framing controls and
202 new focused refusals. The latter comprise 122 changed proofs
and 80 changed conclusions. All three builds rejected reversed
membership at `ZazRecursive`. On the full input the separate build
also rejected reversed membership at `ZbqChecked` and exchanging
the subject and type in its joint-signature `KHas` judgment.

[Reading the two names](#reading-the-two-recursor-names) adds
28 theorems and 28 required conclusions. The 10,934,866-byte book
used 135,383,471 of 200,000,000 work units. The 287 new focused
refusals cover 200 proof changes, 82 conclusion changes and five
definition changes. The separate build rejected all five definition
changes on the full book. It also rejected reversal of membership
and moving the end of the token one byte earlier at `ZbrChecked`.

[The definition body](#a-first-definition-with-a-recursor-body)
adds ten theorems and ten required conclusions. The 11,027,997-byte
book used 135,871,909 of 200,000,000 work units. The 170 new focused
refusals comprise 113 proof changes and 57 conclusion changes.
The separate build rejected reversal of membership and substitution
of the annotation handle for the installed body at `ZbsChecked` on
the full book.

For both stages, regeneration with the pinned seed reproduced the
whole input. Each stage preserved the previous derivations and
conclusions as exact prefixes. The ordinary, separately compiled
and sanitizer builds each checked all statements, ran the 45 logic
and framing controls, rejected reversed membership at `ZazRecursive`
and checked each new group on a slice containing its dependencies.
The three builds use the same [HOL checker](meta.mkt).

The [dependent tests](../../examples/learn-reciprocity/kernel-test.sh)
also introduce `induction` and `recurse` as separate first definitions.
Their annotations use local binders. Comments surround the body token,
including a comment with the other name. Each stream uses the new
name in a theorem with a separate check. Both normal and sanitizer
builds accept them in plain and certificate modes. Swapping the two
bodies, extending or truncating the token, and changing the base
or step index give six refusals in each mode, at the expected name
and line. At this stage the suite rejected 30 plain streams and
83 certificates. The tests do not identify which internal
comparison or cache branch executed.

[Comparison with the declared type](#comparing-the-declared-and-inferred-types)
adds eleven theorems and eleven required conclusions. The 11,115,391-byte
book used 141,011,958 of 200,000,000 work units. The pinned seed
reproduced the whole book with the earlier derivations and conclusions
as exact prefixes. All three builds checked it, the 45 logic and framing
controls and the 168 new focused refusals. The latter comprise
114 changed proofs and 54 changed conclusions. Each build rejected
reversed membership at `ZazRecursive`. On the full input the separate
build also rejected swapping the two arguments of `KsMember` and using
the inferred type in the declared-type judgment at `ZbtBody`.

The production tests wrap both annotations in a `let` returning its
bound variable. Both builds accepted the declarations, later theorems
and requests in both modes. Changing the return to `Nat` produced a
type mismatch at each first definition. The tests check that the
reported expected type is a `let` and the inferred type is a `Pi`.
At that stage the suite rejected 32 plain streams and 85 certificates.
These tests observe behavior. They do not supply a formal execution trace.

[The head cache history](#deriving-the-head-history-and-recursive-calls)
and the recursive call set added 16 and 10 theorems respectively.
[Reading the rows](#deriving-the-shape-of-a-head-reduction) added
nine more. [Substitution and the let bounds](#deriving-substitution-and-the-let-bounds)
added eight each. [Beta arguments](#typing-the-argument-of-a-beta-call)
added another 13, 50 and four theorems. [The heap reads](#recovering-the-argument-match-from-heap-reads)
added 19 and [closure](#excluding-free-locals-from-both-operands)
added nine. [Token recovery](#identifying-the-recursor-in-the-body)
and [tree construction](#constructing-the-syntax-trees) added 21
and 17. [The row equations](#proving-the-row-equations-at-the-chosen-depth)
added 14. [Layout](#deriving-the-tree-layout-from-the-key) added
seven. [Child visibility](#excluding-sentinel-children) added 19.
[Metadata of an inserted row](#metadata-of-an-inserted-row) added 16.
[Preserving the bounds](#preserving-the-bounds-of-all-syntax-rows) added 24.
[Finite indices](#finite-bound-indices), [quotation](#agreement-between-trees-and-decoded-terms)
and [key projections](#compact-and-archive-keys) added ten, eleven and
fifteen. [Comparison rows](#reading-a-successful-comparison-from-memory)
added eleven. [Comparison histories](#comparison-status-across-archive-updates)
added 28. [Flat archive comparisons](#archive-comparison-on-a-flat-vector)
added 16. [Backing heap updates](#comparison-updates-in-the-backing-heap)
added six. [Fresh comparisons](#fresh-comparisons-before-the-success-write)
added 35 and [nested calls](#nested-calls-to-archive-equality) added 32.
[Archive checks](#archive-body-checks-and-joint-replay) added 18.
[Type slot observations](#observing-the-inferred-type-at-offset-seven)
added twelve. [Inference guards and type writes](#from-the-archive-inference-guards-to-the-returned-type)
added 36 and [ordered child calls](#ordered-child-calls-in-an-archive-application)
added eleven. [The archive head cache](#the-archive-head-cache) added
33 and [recursive head calls](#recursive-head-calls-and-a-product-cache-hit)
added 25. [Default dispatch](#default-dispatch-in-the-archive-head-function)
added seven. [Operand calls](#operand-calls-before-a-slow-application)
added eleven. [Zero returns](#zero-returns-from-the-arithmetic-evaluator)
added sixteen. [Opening a lambda](#opening-a-lambda-in-the-archive-head-function)
added eighteen. [Early opening returns](#early-returns-from-opening-an-archive-term)
added seven. [Argument conversion](#checking-the-argument-up-to-conversion)
added twelve. [Head reuse](#reusing-a-head-result-after-argument-conversion)
added eighteen. [Cached type checks](#checking-a-cached-type-against-a-domain)
added eighteen and [declaration body checks](#checking-the-body-of-an-archive-declaration)
added ten. [Comparison lookup](#finding-the-comparison-row) added
twelve. [Bucket publication](#publishing-a-bucket-and-its-collision-link)
added 21. [Archive resets](#bounding-stamps-across-archive-resets)
added eleven and [four memo columns](#preserving-links-across-four-memo-columns)
added eight. [The reset bound](#bounding-resets-by-the-declaration-vector)
added 22. [Family lookup](#reading-back-the-family-group) added
17 and [imported groups](#preserving-imported-groups-through-joint-replay)
added six. All 777 theorems have matching required conclusions.

| Last theorem | Book bytes | Work units of 200,000,000 | Proof edits | Conclusion edits | Definition edits |
| --- | ---: | ---: | ---: | ---: | ---: |
| `ZbuBody` | 11,215,686 | 144,120,477 | 104 | 49 | 19 |
| `ZbvBody` | 11,303,383 | 144,811,282 | 97 | 41 | 32 |
| `ZbwBody` | 11,386,839 | 145,465,707 | 83 | 42 | 22 |
| `ZbxBody` | 11,470,628 | 146,161,974 | 93 | 45 | 22 |
| `ZbyBody` | 11,554,422 | 146,874,787 | 95 | 46 | 16 |
| `ZbzBody` | 11,683,652 | 149,771,333 | 149 | 66 | 18 |
| `ZcaBody` | 11,819,181 | 150,327,622 | 205 | 106 | 17 |
| `ZcbBody` | 11,884,056 | 150,845,028 | 37 | 21 | 8 |
| `ZccBody` | 12,006,609 | 151,747,295 | 193 | 80 | 25 |
| `ZcdBody` | 12,136,679 | 153,293,262 | 104 | 36 | 5 |
| `ZceBody` | 12,302,522 | 154,475,152 | 197 | 88 | 13 |
| `ZcfBody` | 12,385,388 | 154,949,328 | 133 | 50 | 26 |
| `ZcgBody` | 12,465,154 | 155,588,673 | 153 | 56 | 10 |
| `ZchBody` | 12,523,323 | 155,847,309 | 109 | 35 | 10 |
| `ZciBody` | 12,615,832 | 156,599,094 | 153 | 56 | 16 |
| `ZcjAppend` | 12,654,416 | 156,722,256 | 134 | 47 | 5 |
| `ZckBody` | 12,791,583 | 168,469,942 | 265 | 92 | 5 |
| `ZckBody` with finite indices | 12,807,207 | 168,498,935 | 63 | 25 | 7 |
| `ZcmBody` | 12,925,584 | 169,149,358 | 171 | 69 | 0 |
| `ZcnBody` | 12,972,289 | 169,275,183 | 56 | 37 | 12 |
| `ZcoSound` | 12,991,744 | 169,304,863 | 80 | 41 | 6 |
| `ZcpSound` | 13,057,351 | 169,400,694 | 238 | 123 | 46 |
| `ZcqSound` | 13,102,184 | 169,477,584 | 152 | 85 | 28 |
| `ZcrSound` | 13,129,091 | 169,547,671 | 71 | 44 | 27 |
| `ZcsNew` | 13,194,551 | 169,653,138 | 202 | 141 | 89 |
| `ZctSound` | 13,272,630 | 169,785,148 | 317 | 163 | 79 |
| `ZcuJoint` | 13,329,290 | 169,887,119 | 209 | 91 | 51 |
| `ZcvJoint` | 13,369,971 | 169,965,657 | 132 | 71 | 46 |
| `ZcwJoint` | 13,474,993 | 170,174,309 | 313 | 159 | 132 |
| `ZcxResult` | 13,516,393 | 170,235,985 | 121 | 66 | 19 |
| `ZcyJoint` | 13,621,711 | 170,416,566 | 265 | 158 | 80 |
| `ZczJoint` | 13,725,934 | 170,616,404 | 238 | 144 | 70 |
| `ZdaSound` | 13,748,758 | 170,667,956 | 62 | 48 | 0 |
| `ZdbSound` | 13,777,818 | 170,718,867 | 97 | 58 | 18 |
| `ZdcSound` | 13,823,086 | 170,821,543 | 136 | 90 | 31 |
| `ZddSound` | 13,885,999 | 170,950,742 | 222 | 139 | 32 |
| `ZdeSound` | 13,910,695 | 171,001,231 | 90 | 58 | 26 |
| `ZdfEarly` | 13,958,990 | 171,103,311 | 158 | 93 | 8 |
| `ZdgEarly` | 14,024,344 | 171,249,577 | 235 | 132 | 11 |
| `ZdhEarly` | 14,074,949 | 171,335,320 | 255 | 137 | 38 |
| `ZdiJoint` | 14,111,450 | 171,424,207 | 171 | 82 | 59 |
| `ZdjSound` | 14,145,485 | 171,466,138 | 188 | 105 | 44 |
| `ZdkSound` | 14,186,494 | 171,523,439 | 237 | 141 | 35 |
| `ZdlSound` | 14,209,040 | 171,554,601 | 135 | 73 | 35 |
| `ZdmSound` | 14,233,641 | 171,608,668 | 115 | 62 | 37 |
| `ZdnSound` | 14,296,637 | 171,699,798 | 267 | 135 | 96 |
| `ZdoJoint` | 14,342,169 | 171,792,930 | 217 | 103 | 74 |
| `ZdpJoint` | 14,365,421 | 171,858,336 | 109 | 59 | 1 |

Each pinned seed rebuild reproduced its book. Through `ZchBody`
the preceding derivations and conclusions were exact prefixes.
The `ZciBody` stage changes the two constructor relations to match
the new entry check. It retains the unguarded inner operations
and replays all intervening derivations. The three builds
checked the complete inputs, the 45 logic and framing controls
and each stage's focused refusals. All rejected reversed membership
at `ZazRecursive`. The separate build also rejected all 1,506 definition
changes on the corresponding full books. Through `ZcnBody` it rejected
reversed membership at the final declaration of each stage. For
`ZcoSound`, `ZcpSound`, `ZcqSound`, `ZcrSound`, `ZcsNew` and `ZctSound`
it rejected reversed operands in declarative equality and, separately,
reversed denotations in the final conclusion. At `ZcuJoint`,
`ZcvJoint`, `ZcwJoint`, `ZcyJoint`, `ZczJoint`, `ZdiJoint` and `ZdnJoint` it rejected
using the imported declaration count for the final graph and moving
the request section back one byte. It also rejected swapped membership
in `ZcuSound` and `ZcvBody`, and swapped value and type vectors in
`ZcuStandalone`, `ZcvStandalone`, `ZdiStandalone` and `ZdnStandalone`.
For `ZdoJoint` and `ZdpJoint` it rejected changing the final
declaration count or moving the request start back one byte.
For `ZdpJoint` it also rejected reading the imported group column
in place of the final one during the block pass. Swapping type
and value in the conclusions of `ZdoStandalone` and `ZdpStandalone`
failed. It rejected a swap of the subject and expected type in
the conclusion of `ZdiImage`.
At `ZcxResult` it rejected
reversed typing and reversed membership separately. At `ZdaSound`,
`ZdbSound`, `ZdcSound`, `ZddSound`, `ZdeSound`, `ZdfEarly`, `ZdgEarly`
and `ZdhEarly` it rejected swapped operands of declarative equality
and swapped denotations in the semantic conclusion. At `ZdjSound`,
`ZdkSound`, `ZdlSound`, `ZdmSound` and `ZdnSound` it rejected swapping the subject
and expected type separately in the
projected call, the typing judgment and the semantic conclusion.
The separate build also rejected four changes
to the local definitions of the position, address, value and limit
in `ZcrStore` on the full book. These count among the 71 proof edits.
Other full-book refusals moved the
history to the comparison exit, reversed inclusion of the call set,
restricted the local data premise to the roots, read the replacement
result in the input heap or dropped the shared binder interpretation.
The next changes replaced `ZaiValid` with `ZamArg` and `ZcaShape`
with `ZaiValid`. Two more substituted the declared tree or handle
for the inferred one in `ZcbMatch` or `ZccSite`. In `ZcdBody` the
extra change replaced the local variable law with closure of the
inferred operand alone. The next three changes substitute tag 6 for
tag 7, reduce the tree construction depth by one step and read the
sentinel in place of the requested handle. Both layout stages also
reject reading the tag instead of the loose bound. Rejection checks
the identity of a conclusion. It does not establish the negation of
the changed statement.

For `ZcjAppend` the independent build also rejected reading the
loose bound a second time in place of the newest local.

The independent build rejected changing the postcondition of
`ZckInsert` to the precondition and swapping the membership
arguments in `ZckBody`. The first version of the search proof
computed equivalent buffer expressions in different forms. Replay
exhausted its budget while checking the `CyRegistered` claim.
An instrumented diagnostic run measured 245,617,560 units. Sharing
the definitions of the last handle, row count, address, length
and capacity with `ZtInner` brought the proof within the existing
budget. Neither the checker nor the claim changed.

The index stage changed the index premise of 22 earlier results.
The full replay rejected replacing the endpoint three by two in
`ZckBody`. The next two stages each rejected reversing the arguments
of the final typing and membership judgments. The key stage preserves
the earlier abstract book as a separate replay. The specialized book
replaces one sort and three constants and checks the earlier claims
again before the fifteen additional ones. The separate build also
rejected all 105 key changes on the complete 5,149-theorem book,
including all 93 proof and goal edits and twelve definition changes.

For `ZcpSound`, all three builds also exercised 21 edits to
`terms.mkt`. The reader rejected eleven unrecognized forms without
emitting a projection. Ten well-formed changes to key operands, return
tests, recursive operands and writes reached the checker. Each failed
at its corresponding source contract on the focused input and again
on the full book with the separate checker.

The comparison reader rejected 16 changes to `compare`
and 17 to `equal` without emitting a relation. Another 19 and nine
edits respectively changed projected operands, guards and writes.
These failed the independent source contracts on the dependency
slices and on the corresponding complete books.

The inference reader rejected 27 unsupported edits without output.
Twenty other edits changed the projected guards, offsets, store or
return. The independent checker rejected each at `ZcwHit` or
`ZcwExitOk` on the focused input and on the complete book.

The head cache reader rejected 32 changes without output.
Another 23 changed its projections. The checker rejected each at
the intended theorem on the focused input and the separate build
also rejected each on the full book.

The default dispatch reader refused 25 unsupported source changes
without emitting a relation. Changing one of the four dispatch codes
to any of the other four supported values or initializing the answer
to zero changed the projection. All 17 changes failed at `ZdaOpen`
on the focused input and on the separate full replay.

The evaluator reader refused 47 unsupported source changes without
output. Another 24 changed the dispatch, operand choices, payloads
or arithmetic guards. Each changed projection failed at `ZdcZero`,
`ZdcOperands` or `ZdcReasons` on the dependency slice and with the
separate checker on the full book.

The lambda branch reader refused 63 source changes with no output.
Another 43 changed the evaluation, reduction, rebuild, opening or
return decision. Each failed at `ZddRead` on the dependency slice and
with the separate checker on the full book.

The early opening reader refused 49 edits without output. Another
43 changed the loose column, scope checks, call operands, variable
tests or returned handle. All failed at `ZdeRead` on the focused
input and with the separate checker on the full book.
Those counts include six refusals in each mode for changes to
`tick`. One mutation writes to the arena on success. After adding
the helper check, both readers emitted identical definitions for
the unchanged source and for each of the 43 supported changes in
their respective modes.

The bucket reader rejected 39 changes without output. Thirteen
other edits changed the stamp, head, link or stores. All thirteen
failed at `ZdkSource` on the focused and complete inputs. The two
original row projections remained byte-identical.

The generation reader rejected 36 changes without output. Five
changed projections failed at `ZdlSource` on focused and complete
inputs. All three builds also rejected replacing the stored
collision link with zero at `RwArchiveStore` on the complete book.

For the reset bound the readers refused 47 changes without output.
Thirteen changed projections failed at `ZdnSource` on both the
focused and complete inputs. Splitting the focused controls across
four runs covered the same 498 proof, definition and conclusion
edits plus all 60 source cases.

The four partitions also covered the 394 family lookup edits and
169 imported group edits on their corresponding dependency slices.

These forty-eight stages account for 13,020 proof, definition and
conclusion changes. The constructor check added five source and
27 generated C refusals. The archive reader rejected changing
EQUIV from 16 to 15. The cumulative count includes earlier stages.
The refusal tests ran against their respective inputs and dependency
slices. The complete set has not run against the final book.

The [executable tests](../../examples/learn-reciprocity/kernel-test.sh)
also expose a lambda through a let and apply it to the declared
product type. Changing the lambda to return a different type gives
a mismatch at the first declaration for both recursors, before the
later theorem. The original cases brought the counts to 34 plain
streams and 87 certificates. A further pair changes only the
lambda domain to `Type`. The checker rejects the application
on the first line. It expects `Sort1` and infers `Sort0` for the
induction product or `Sort2` for the recursion product. The test
compares the complete plain and certificate diagnostics. Both the
ordinary and sanitizer builds rejected 36 plain streams and 89
certificates in the extended suite.
The product argument in this regression is outside `ZamArg`.
The sort judgments below cover its mathematical type. The test
observes the executable. It supplies no proof that the projected
operations follow from running those bytes.

The parser tests place both recursor names and a closing parenthesis
inside comments on either side of the body. A space, tab, carriage
return, line feed or the comment itself terminates the actual name.
Both plain and certificate mode accepted the ten valid inputs.
Changing the case of any one of the three letters caused rejection
at line four. The diagnostics matched across modes in all thirty
cases. The two builds each rejected 66 plain streams and 119
certificates in the complete dependent suite.

#### Earlier checks on the term table and scratch storage

At 3,631,622 bytes the former 65,537-bucket term table exhausted the
200,000,000-unit replay budget at `IcDecoded`. Each collision costs
a probe. With 524,287 buckets the same input consumed 58,645,406
units in an instrumented run. [meta.mkt](meta.mkt) still compares
all three term fields, charges each probe and refuses exhaustion.
The fuel, nesting and term limits are unchanged. A unit test forces
two symbols into the same bucket and checks the exact fuel required
to retrieve the older one. Both rebuilt checkers repeated the
single-heap and instruction semantics prefixes, the 28 logic cases,
64 previous primitive-reader cases and the 61 cases from instruction
semantics through the post-store frame. Other earlier refusals retain
their staged results. A separate
normal rebuild produced identical checker C and accepted the final input.

The 3,187-theorem input reached the limit of 24,000,000 words at
`KzExample` with 98,180,324 units of fuel remaining. [The checker](meta.mkt)
now keeps the declared proposition and releases temporary terms after
each successful proof comparison. It also releases each separate
required conclusion after checking it. On the same 3,174-theorem
input, instrumented runs measured 23,997,894 words before this change
and a high water mark of 1,291,464 words afterwards. Work fell from
102,136,532 to 81,059,152 units. These are counts of term storage and
charged work, independent of wall time.

Each bucket insertion prepends a link. Cleanup verifies and removes
the links in reverse order, charging one unit per removal. A retained
application can cache only a retained result. All six fields of a
reused record are rewritten. Tests exercise collisions, partial fuel
exhaustion, cached reductions, statement lifetimes and refusal of a
changed goal after reuse. Recomputing an uncached result and charging
for cleanup can change which inputs fit the budget. The limits and
proof rules are unchanged. Both builds repeated the 28 logic controls
and the full positive input from the preceding lambda stage.

The 3,429-theorem input exhausted the 200,000,000-unit budget while
comparing the last required conclusion, `ZzSound`. [The independent
checker](meta.mkt) now reuses capture-avoiding substitutions and
weakenings within a single generation of the term arena. It compares
the full key on each hit. The key records the generation, input term,
cutoff, recursion depth, operation and operand. One slot per hash
value holds the last completed result. Advancing the generation
before cleanup invalidates all entries before an index can be reused.
Each lookup still enters the charged traversal. The original 65,536
entries took 393,216 words when allocated. The budget and recursion limits
are unchanged.

Instrumented ordinary builds on the same 3,413-theorem input charged
197,623,875 units before this change and 153,160,441 afterwards.
Both accepted it with the same 6,321,918-word peak term vector.
The cache adds separate storage and work per lookup. On this host
the measured user CPU time increased from 2.66 to 3.48 seconds on
that input. The 3,429- and 3,448-theorem inputs used 160,909,353
and 168,649,210 units. The physical operation stage used 176,564,011
units, the bucket stage used 185,486,981 and the common decoder
used 193,368,426. Both builds repeated the 28 logic controls and
checked the six inputs from binder comparison through the common
decoder. Unit tests force
key mismatches, check the depth and fuel limits, reuse a temporary
index and distinguish equal numeric operands for the two operations.

At the common decoder stage the term table grew from 524,287 to
1,048,573 slots, about 4 MiB more on this host. At that stage the walk
cache retained 65,536 entries. Its slot calculation includes recursion depth,
so walks of a shared subterm at different depths need not evict each
other. The exact comparison, charges and limits are unchanged. A unit
test checks reuse at two depths. On the same 5,640,194 bytes the two
instrumented ordinary builds used 193,368,426 and 178,984,810 units
respectively. The peak term vector stayed at 6,321,918 words. Both
replays returned the same counts and exit status. Measured user CPU
times were 4.87 and 4.77 seconds in single runs on a busy host.

The rebuilt normal and sanitizer checkers repeated all six complete
inputs, 28 logic controls, 41 node reader cases, 102 proof edits and
16 altered conclusions from the bucket and common decoder stages.
The 16 diagnostics matched the earlier output byte for byte in each
build. Running the source and C readers again reproduced the same
book in both builds. A separate ordinary rebuild generated identical
checker C and accepted the book.

Of the first 98 name-array cases, the readers
refused nine malformed sources before projection. The HOL checker rejected
21 changed projections and 68 changes to the formalization. The reader
tests include changing the active count, cursor restoration, the stored
theorem handle, the graph index, the sort field, the phase gate, the
entry argument and the graph row widths. The next six runs added 77
changes to the formalization. These include reading an old slot, losing
a live field during a copy, swapping the theorem bit, using the wrong
request base, changing the end cursor and selecting the wrong mode.
The theorem count gives no measure of production path coverage.

Both builds used frozen source copies and Apple Clang 21.0.0 on ARM64.
The earlier checker builds used the C11 snapshot with decompressed SHA-256
`fa4615810013fe8c64c34a7f086516379d615c5bc3535dd7cb5789194edc630f`.
For the generated entry tests the seed was rebuilt from
`01acac01da1f467ea198b605ca5765cbaafd47ecdefd652a99fc7001f84aa2a9`.
Both seeds produced identical C for the versions of `meta.mkt` and
`kernel.mkt` used at that stage. The term-table rebuild used the
second seed. For the head and sort tests, a fresh build of the
second seed reproduced the earlier `dependent.c` byte for byte.
The installed seed produced different unrelated runtime helpers
but the same ten `headread` definitions. The staged runs used the
driver to assemble the new proof sections on the verified prefixes.
Reassembling with all the readers reproduced the same final input
in both builds.
For structural comparison, neutral reduction and the constructor
proofs, the final builds used a fresh seed from the snapshot with
decompressed SHA-256
`eb42cef470e64f91c24ef6af32dcc2dec1eb462f87abc1f44204b3b8f15273eb`.
It reproduced the earlier independent checker's C. The last change
to the allocation test affected only that test function in generated
C. Both builds repeated the kernel tests and certificate replay and
reproduced all source and C projections after this change.
The driver checks the snapshot when there is no existing seed executable.
The digest identifies the bootstrap input. The HOL checker still reads
and verifies every derivation.

The separate [dependent tests](../../examples/learn-reciprocity/kernel-test.sh)
accepted the closed identity twice in one request section and rejected
68 invalid certificates. The plain-mode tests accepted a theorem with
no requests, an interleaved stream with three checks and nine binder
definitions followed by an identity proof and check. They rejected
fifteen invalid streams, including a forward reference, an alias of a
sealed handle registered as a definition, eight incorrect product
levels and a lambda returning the proposition in place of its proof.
Each incorrect level had to report the expected inferred sort.
The ordinary and sanitizer builds repeated the plain tests with
`ReducedDomain`, `LetBody`, `LocalBeta` and `ReducedLambda`.
Each example below also ran in isolation, followed by the identity
theorem and its check. The unmodified kernel accepted all five.
To distinguish the branches, four temporary copies of
[kernel.mkt](kernel.mkt) refused one additional case apiece.
The first three refused a non-SORT input to `sort_of` at just the
named call site. The last refused a non-SORT input when offset five
was already nonzero. Each refusal had to name the tested definition.

| Definition | PI body | PI domain | LAM domain | Populated head memo |
| --- | --- | --- | --- | --- |
| `ReducedBody` | Refused | Accepted | Accepted | Accepted |
| `ReducedDomain` | Refused | Refused | Accepted | Refused |
| `LetBody` | Refused | Accepted | Accepted | Accepted |
| `LocalBeta` | Refused | Accepted | Accepted | Accepted |
| `ReducedLambda` | Refused | Refused | Refused | Refused |

These results distinguish executed branches. They do not supply
the history or typing premises of the theorems. The temporary
changes are excluded from the staged HOL counts.

Both builds accepted a valid theorem padded to exactly 33,554,432 bytes
and rejected it with one extra space. The entry tests also checked
missing input, a closed input descriptor, six invalid first arguments
and two extra arguments, including an oversized one.

Production joint replay verified both all-prime laws using the pinned
norm archive. It checked primitive signatures, 1,540 inductive blocks
and 116,712 declaration bodies. The joint run included 2,757 native
declarations and 49 required conclusions.

## Where to start reviewing

| Path | Main checked conclusion | Input still required |
| --- | --- | --- |
| Small, both modes | [HzSound](meta/invert-h-sound.goal) supplies the decoder, installed rules, initial cache reachability and final bucket validity for the two branches below. | A successful `HkMain` with the [registration trace](meta/invert-h-adapt.proof), a subsequent arena log and the [command trace](meta/invert-f-visible.proof) for each decoder satisfying the reconstructed conditions. |
| Small, plain | [IlSound](meta/loader-sound.goal) gives the installed rules and uses [IaSound](meta/driver-start.goal), [DxSound](meta/driver-sound.goal), [NuSound](meta/reader-entry.goal) and [OuSound](meta/plain-run.goal) for the command results. | A zero return in [HkMain](meta/host-main.proof) with [IlStartup](meta/loader-startup.proof) and [DxCall](meta/driver-call.proof) in the successful callback, command traces and compact layout and decoding laws. A stream may have no check commands. |
| Small, certificate | [IlSound](meta/loader-sound.goal) also recovers exactly one argument after the program name, its four bytes, source intervals, typing and membership for every request via [CeProject](meta/cert-route.goal) and [PySound](meta/prefix-sound.goal). | The same entry and representation premises, including traces of inference, head reduction and checking. |
| Archive comparison hit | [ZcrSound](meta/invert-zcr-sound.goal) derives declarative and semantic equality of the decoded operands at a successful cache read. | A reachable signature, [heap history](meta/invert-zcr-trace.goal), [field equations](meta/invert-zcr-image.goal), index and flag laws, key and status reads. |
| Archive equality call | [ZctSound](meta/invert-zct-sound.goal) derives both equalities for the input terms before interning. | A reachable signature, live inputs, [prior history](meta/invert-zcs-trace.goal), encoding laws and a [projected success](meta/invert-zct-source.goal) with evidence for the branches and heap effects. |
| Archive body check | [ZcuBody](meta/invert-zcu-body.goal) derives typing and membership. [ZcuStandalone](meta/invert-zcu-standalone.goal) and [ZcuJoint](meta/invert-zcu-joint.goal) use the checks across declarations. | An initial cache and complete intervals of operations, the open synthesis derivation, the equality projection and a [walk](meta/invert-zcu-walk.goal) with the appropriate graph and base signature premises. |
| Archive inference at return | [ZcvStandalone](meta/invert-zcv-standalone.goal) and [ZcvJoint](meta/invert-zcv-joint.goal) derive the same results from observations of the returned types. | A [single history per declaration](meta/invert-zcv-action.proof), including the head step, both type observations for a checked body, justified writes and the earlier graph and signature premises. |
| Archive inference guards and store | [ZcwStandalone](meta/invert-zcw-standalone.goal) and [ZcwJoint](meta/invert-zcw-joint.goal) derive the type observations and final writes. | [Inference paths](meta/invert-zcw-infer.proof), decoded branch evidence before a fresh write, intermediate operations and the earlier signature, graph and representation premises. |
| Application on a cache miss | [ZcxResult](meta/invert-zcx-result.goal) proves typing and membership for the application and its returned type. | The [ordered calls](meta/invert-zcx-application.goal), decoding, heap, signature and foundational hypotheses. |
| Archive head cache | [ZcyHeadOk](meta/invert-zcy-head.goal) derives the head judgment and effects. [ZcySound](meta/invert-zcy-sound.goal) derives equality. | The projected head path, prior history, branch witnesses, decoding, representation and semantic premises. |
| Recursive head calls | [ZczResult](meta/invert-zcz-result.goal) uses the finite tree in an application. [ZczRepeat](meta/invert-zcz-repeat.goal) constructs two calls for a product. | The application still requires the tree. The product case requires a represented row and heap update, decoding, prior history and the displayed word laws. |
| Archive | [KtBodies](meta/archive-typing.goal) types every ordinary and theorem body. [MaSound](meta/archive.goal) derives validity of the final table and excludes a closed derivation of falsehood. | `MaLoop` for typing. Semantic validity also requires initialization, boundary and family checks, and proofs that these checks justify the extra rows in the starting signature. |
| Joint | [NgSound](meta/reader-sound.goal) derives the histories and request log, typing across the final declaration vector, validity of the signature and validity of the requests. [PjrReadback and PjrNoFalse](meta/joint-requests.goal) recover the source bytes and exclude an absurd request. | [NgRun](meta/reader-run.proof), one `MaAccepted` for the final graph, the archive premises above, word encoding, three-word addressing, graph layout and decoder laws. |

These statements quantify over successful traces. The independent
checker does not execute the production kernels. For example,
[PqNonempty](meta/requests.goal) proves that the trace log includes
ordinal zero and that the ordinals below the final count select unique
rows. It still takes a trace. A proof that the executable constructs
such a log must also account for the actual storage behind each row.

### From the command line to the reader loops

[mainread.mkt](mainread.mkt) matches the production wrapper, temporaries,
short-circuit branches and calls in `f_main`, the byte comparison and
the registered cleanup. [hostread.mkt](hostread.mkt) checks the argument,
input, byte-vector, view and runtime check helpers. [runread.mkt](runread.mkt)
recognizes the entire generated `run` body including diagnostics, storage
cleanup and returns. [skipread.mkt](skipread.mkt) recognizes both loops
of `skip`. [initread.mkt](initread.mkt) checks the arena construction
through the call, the body of `initialize` and the reservation and push
helpers. [telread.mkt](telread.mkt) recognizes the complete generated
`telescope` and `primitives` bodies. [primread.mkt](primread.mkt)
recognizes the early guards, budget decrement, type-cache test and
reload, the path through
the `PRIM` arm of `synth`, the common
return checks, both bounds tests, the cache store and return, plus
the field accessors and arithmetic and read helpers. It skips the
untaken alternative as one balanced compound statement, rejects
directives there and includes that text in the macro hygiene check.
It does not establish the behavior of the skipped arms.
The `app` mode checks the route past the eight earlier tags to
APP. It matches the intervening comparisons, the direct `equal` call
inside that arm, the final assignment and the enclosing returns to
the shared tail. It produces no definitions. The driver requires
this check, `primread ops` and `headread app` on the same C input.
[nodestore.mkt](nodestore.mkt) matches the generated `node` body,
the field accessors, reservation and push helpers. It projects the
three comparisons and eight pushed operands into `ErGate` and `ErStore`.
Its `bucket` mode projects the three inputs to the index calculation.
Its `walk` mode emits the short-circuit tests in `ZgProbe` with the
three comparison operands from the loop. It checks the zero test,
getter offsets, link load and return before emitting any output.
Each mode requires canonical values for operands it does not emit.
The reader matches the remaining body and the numeric literals exactly.
[headread.mkt](headread.mkt) checks the generated guard, memo test
and reload, field reads, dispatch, bounds tests, direct store and
return of `head`, along with `sort_of` and the relevant helpers.
[HzCode](meta/invert-h-code.goal) connects the ten default operands
to the commands used in the proofs. The same reader checks the LET
arm, `open_body` and both branches of `replace`. Its `let` and
`replace` modes emit eight and thirteen more operands respectively.
It locates the sole `replace` call in `synth`, checks the PI/LAM
guard and preceding calls, then follows the lambda branch through
the PI constructor and output assignment. The `close` mode emits
seven operands for [LzCode](meta/invert-l-code.goal). The `beta` mode
checks the two recursive calls, the tag and body loads on the
function result, the call to `open_body` and the assignment of the
second result. It emits the two depth increments and the lambda tag
for [NzCode](meta/invert-n-code.goal). The `app` mode anchors the
application branch in `synth` at the unique call to `equal`. It
checks the call identities, arguments, optional returns, diagnostics,
opening and assignment. [SzCode](meta/invert-s-code.goal) uses its
six projected operands. The `neutral` mode follows the non-lambda,
non-successor APP alternative in `head` through the node call,
the two spine lookups, the member and product tests, the recursion
guard and the memo store. It emits six operands for
[VzCode](meta/invert-v-code.goal). The projection takes the first
non-APP exit in each spine lookup. In `synth`, [synth_pi](headread.mkt)
checks the nested PI alternative through the returned node handle.
The [product proof](#recursive-synthesis-of-dependent-products)
still requires a successful projected run.
The `equal` mode follows the `equal` wrapper into `compare`. It
checks the option constructors and returns, the short-circuit
guards before the speculative loop, and both calls to `head`
through the comparison of their results. It emits nine operands
for [TzCode](meta/invert-t-code.goal). The body of the speculative
loop and the structural comparison suffix are outside this projection.
The `structural` mode additionally recognizes the suffix through the
recursive APP return and emits six operands for [UzCode](meta/invert-u-code.goal).
Both modes leave the speculative loop body opaque.
The `speculate` mode checks both loops, their exits and the remaining
comparison code through the final binder call. It emits the scan
start, limit, both APP tests and the two changes to the recursive
arguments for [XzCode](meta/invert-x-code.goal). The projection uses
the `equal` and `structural` operands from the same C input. The
matcher checks the literal LOCAL tag and the final depth increment
directly. [YzTailRead](meta/invert-y-tail.goal) uses these constants
in the direct-return projection of the binder suffix.
The `fresh` mode matches the complete counter read, checked addition,
assignment, second read, call to `node` and return. It emits the
increment for [ZzCode](meta/invert-z-code.goal). The driver requires
the fresh and comparison projections from the same generated file.
The [shared matcher](cpattern.mkt) binds numbered temporaries,
record and storage names, and the identities of `run` and `skip` across
their declarations, definitions and calls. It checks the generated
dialect with the production macro definitions.

* [HaCases and HaKeyword](meta/host-args.goal) separate a missing argument,
  an oversized argument and a copied argument. The option array is reused.
  The two snapshots retain only the observations needed at each call.
* [HvReadyAfter and HvAppend](meta/host-vector.goal) follow reservation
  with additional count one, including reuse, exact growth and doubling.
  They prove the post-increment fits and that a successful store appends
  the requested byte while preserving every initialized byte. The copy
  law applies only inside both allocations.
* [HiError, HiEOF and HiDrain](meta/host-input.goal) exclude a read error
  on a returning EOF branch. Induction over the loop derives a matching
  `EcRead` prefix from each completed push. The empty slice may point at
  a separate literal. The proof requires no bytes from that literal.
* [HkProject](meta/host-main.goal) excludes both usage-error exits and
  derives the source-level `EcMain` with its argument snapshots.
  [HkSound](meta/host-sound.goal) combines this with the command proofs.
  Its conclusion uses the original byte stream and the actual option
  length and bytes. Plain mode gives `argc <= 1`, allowing a host that
  supplies no program name. Certificate mode gives `argc = 2`.
* In the reverse direction, [HnReserve](meta/host-reserve.goal) and
  [HnRead](meta/host-reach.goal) construct a modeled execution for each
  natural length within the input and machine limits, given a driver
  result on that input. [HnPlain and HnCert](meta/host-witness.goal)
  exhibit the two successful paths, the latter given a `cert` snapshot.
  These witnesses allow successful allocation. They make no claim that
  the host can always supply the memory.
* [DgExact](meta/driver-bounds.goal) proves the final scan index equals
  the input length. [DsPlain and DsCert](meta/driver-scan.goal) recover
  the marker count and the stop positions from writes to three cells.
  The third cell keeps the length in certificate mode. `DgFilled`
  constructs the fill loop for any length. `DgEmpty` and `DgTwo`
  construct scans of an empty buffer and two zero bytes respectively.
  These witnesses exercise framing alone.
* [DgProject](meta/driver-skip.goal) relates the two cursor loops to the
  lexer's skip relation. `DgStop` and `DgOpen` recover the input bound
  from the section-end comparison or the next successful token read.
  The [command header proofs](meta/driver-step.goal) apply this result
  to definitions, theorems and checks.
* [DdCycle](meta/driver-loop.proof) uses one numeric segment index, the
  stop array, a name vector and the two counters. [DdPlainLoop](meta/driver-plain.goal)
  proves that a plain run stays in segment zero. [DdCase](meta/driver-index.goal)
  and [DdCertLoop](meta/driver-cert.goal) relate the saved and current
  check counts to the request segment. [DxProject](meta/driver-call.goal)
  transports the resulting `NoRun` or `NcRun` through the argument and
  input model. [DxSound](meta/driver-sound.goal) uses this result on
  the same host stream and snapshots.
* [IaFilled](meta/driver-fill.goal) gives the length, capacity bounds
  and value of every initialized word after the push loop, using
  arbitrary initial storage. [IaBoth](meta/driver-zero.goal) applies it
  to both vectors. The reader checks both occurrences of the bucket
  count 2,097,169. The proof works for any natural bucket count.
  The data vector has eight words. An aligned in-bounds offset in that
  vector must be zero. Each initialized bucket contains the empty link.
* [IaBase](meta/driver-arena.goal) obtains the initial decoding and
  collision-link invariants from this row, the alignment and field
  interpretation, and the decoder's sentinel convention. `IaLoaded`
  preserves reachability under the syntax effects of primitive loading.
  [IaSound](meta/driver-start.goal) replaces the `PnReach` premise of
  `DxSound` with the two fill traces and these representation and
  loading premises.
* [IhSplit](meta/loader-host.goal) extracts the initialization trace
  carried by the successful callback. [IlBoot](meta/loader-startup.goal)
  derives the earlier startup premise and an indexed rule vector from
  the two fills and [eleven successive calls](meta/loader-batch.goal).
  [IlSound](meta/loader-sound.goal) combines both results for the
  same host input and post-registration arena.

The C readers are trusted translators. Their interpretation assumes the
production preprocessor configuration, the C ABI and integer operations,
stable argument strings, `ENOENT = 2`, a distinct negative buffer error,
the `getchar` and `ferror` contract, preservation of the initialized
overlap by successful `realloc`, and the usual byte load and store laws.
The semantics overapproximates failures. In particular, a needed
allocation may fail, and `HkReturn` permits every nonzero driver return.
For a zero driver return, `DxCall` requires a bounded scan and the
numeric loop trace. The proof derives `NoRun` or `NcRun` from them.
The successful reserve and push interpretation, decoding laws, command
operations and the choice of arena for compact lookup remain premises.
`IaLoad` describes row appends and changes that preserve the live
domain. An individual call can leave the syntax arena unchanged.
`IlStartup` requires eleven successful registrations even in this case.
Matching a callee's signature does not establish its semantics.
The interpretation assumes
that printing, diagnostics and cleanup preserve the modeled state and
return code on normal completion. It also assumes defined C execution.
The C compiler and the translation from instructions to traces remain
outside the proof.

### From primitive literals to rule lookup

The `rows` modes of [telescopes.mkt](telescopes.mkt) and
[telread.mkt](telread.mkt) return the source and emitted literals in
call order. Replay compares their bytes before checking the proof.
The `text` mode spells each source literal as a chain of single-byte
observations ending at its exact length. [IlRead](meta/loader-read.goal)
uses the empty physical reader, a recursive parse trace and the two
caller guards to derive an empty-scope grammar judgment on that span.

[IlTyped](meta/loader-kind.goal) derives a sort judgment and its set
interpretation from the inference and head traces. [IlRegistered](meta/loader-call.goal)
uses this result for the handle actually pushed. [IlPushed](meta/loader-store.goal)
proves capacity and preservation of earlier handles across reallocation.
[IlRetain](meta/loader-chain.goal) separately proves that earlier live
handles keep their decoded terms. [IlStep](meta/loader-step.goal)
transports the earlier slots across both changes. [IlIndex](meta/loader-lookup.goal)
characterizes the emitted guard and checked subtraction in both directions.
[IlSelect](meta/loader-access.goal) recovers the live typed cell at
every admitted index of the completed vector.

[IsPosition](meta/loader-schema.goal) and [IsSelected](meta/loader-canonical.goal)
pair this cell with the canonical primitive constant and type at that
position. The proof distinguishes the three positions whose constants
all denote the empty set. [IbInspect](meta/loader-forms.goal) independently
renders each expression as bytes and as a term under [eight possible
binder names](meta/loader-words.proof). Both projections agree with the
source translations by reduction. Its universal predicate tests both
directions, including for missing variables.

**The parser premise is discharged.** [IgGrammar and IgAgreement](meta/invert-grammar.goal)
prove the premise of [IbAgreement](meta/loader-reduction.goal) and
apply it to all eleven rows. For every global map, input stream and
natural length matching a row's literal, any successful empty-scope
`PqParsed` judgment covering that span returns the row's type up to
`McSame`. The only premises of this implication beyond the row, bytes,
length and parse are `BiInj`, `BiSep` and `BiKeys`. These describe
mathematical indices and syntax constructors. No set hierarchy or
assumption of semantic soundness enters this argument.

* [IxUnroll](meta/invert-unroll.goal) exposes the outer rule of a
  successful parse and keeps the recursive parses available at arbitrary
  predicates. [IxOrdinary](meta/invert-plain.goal) and
  [the three nonzero mode results](meta/invert-modes.goal) specialize
  it to the modes used in the literals.
* [IzGap](meta/invert-skip.goal) and [IwEnd](meta/invert-word.goal)
  locate the next visible byte and the end of a word. [ItRead](meta/invert-token.goal)
  recovers the byte-list name and unconsumed suffix for each of the
  [17 spellings](meta/invert-names.goal). [ItAtom](meta/invert-atom.goal)
  excludes the parenthesized rules for a bare word.
* [Fixed names](meta/invert-fixed.goal) and [local variables](meta/invert-local.goal)
  have separate proofs. The [environment](meta/invert-env.goal) tracks
  shadowing and weakening, including the anonymous slot of an arrow.
  [InBind](meta/invert-bind.goal) handles the named binder's lookahead.
  [IqMore](meta/invert-arrow.goal) handles the domain and codomain.
  [IjApply](meta/invert-spine.goal) proves left association by preserving
  the argument loop after each prefix.
* [IrJoin](meta/invert-render.goal) and [IrGroup](meta/invert-wrap.goal)
  account for separators and parentheses. [IuKey](meta/invert-intro.goal)
  and [IuGroup](meta/invert-group.goal) distinguish a keyword from an
  application. [ImFinish](meta/invert-term.goal) specializes the
  resulting prediction to the entire literal. This proof constrains
  successful parses. It does not establish that parsing succeeds or
  construct the parse trace from execution.

`IlTyped` uses inference traces relative to the full independent
initial signature. [IpRead](meta/loader-prefix.goal) covers reads of
the already installed prefix after further arena changes.
[IpSequence](meta/loader-sequence.goal) permits each call derivation
to use this property for just its incoming vector. It discharges those
premises in order, starting from the empty vector.
[IgDuring](meta/invert-lookup.goal) now supplies the grammar proof to
[IpDuring](meta/loader-during.goal). Each call may rely on typed reads
of its incoming vector at states related by `IaLoad`.
[IgBatch and IgAdapter](meta/invert-batch.goal) transfer those premises
to [IpEntry](meta/loader-entry.goal).

[IgSound](meta/invert-sound.goal) composes that callback with
[IlSound](meta/loader-sound.goal). It retains the plain and certificate
conclusions and the physical table. [IgResolved](meta/invert-lookup.goal)
uses [IsResolved](meta/loader-agreement.goal) to obtain a primitive
constant with typing and semantic membership at the decoded type
handle in every reachable signature.
[IgStable](meta/invert-stable.goal) extends this result to
any later state with the same vector, a live row prefix and a decoder
satisfying `McDecode`.

### From a primitive node to its cached type

[IcUnique](meta/invert-unique.goal) proves uniqueness of the decoded
constant for a given tag and payload. [IdCode](meta/invert-dictionary.goal)
gets the code from the fixed-name dictionary at a successful lookup.
[IcDecoded and IcDeclared](meta/invert-concrete.goal) identify the
constant with the decoded input and obtain the signature entry at
the two actual handles. [IcBefore and IcLater](meta/invert-answer.goal)
apply this argument to a registration prefix and the completed table.
[IcLoaded and IcEntry](meta/invert-ready.goal) supply the latter read
property to a command callback. Specializing that callback to `DxCall`
produces the entry premise used by `IgSound`.

The generated guard reads the tag and first field. The zero second
field in [IcFields](meta/invert-fields.proof) needs its own proof.
[IcCreated](meta/invert-created.goal) gets it from the complete key
comparison on a hit and from the eight-word store on allocation.
The same file proves preservation under a type-pointer update and
under a fresh write when the handle stays live.
[IcNode](meta/invert-node.goal) preserves the live syntax prefix and
the invariant on collision links. [IcFixed](meta/invert-range.goal)
derives an in-range slot for every entry with tag 13 in the projected
fixed table. It uses the completed vector length of eleven.

[IcDirect](meta/invert-direct.goal) starts with a loader trace, a live
prefix and a fixed primitive emission. It derives the slot and
signature entry in the immediate result state. Given a subsequent
cache write it also yields the loader transition, a call to
`MmInfer`, independent typing and set membership. [IcSynth](meta/invert-resolved.goal)
handles a later read with explicit row and lookup premises.
[IcStableCache](meta/invert-infer.goal) justifies the new type pointer
from the pre-store signature. It uses the preserved keys to decode
the result after the store without relying on the new cache entry.

[FvDirect](meta/invert-flat.goal) replaces the row update and
unchanged-domain premises with the flat store and its two views.
The data vector has stride eight, independently of the name vector.
[FaColumn](meta/invert-offset.goal) relates addition to column
addressing. [FvFinite](meta/invert-finite.goal) proves that the
address is in bounds and that other live cells are unchanged.
[FwSix](meta/invert-pack.goal) and [FvTarget](meta/invert-keep.goal)
reassemble the row, preserving the link at offset seven.
[FvWrite](meta/invert-physical.goal) and [FvEdit](meta/invert-address.goal)
transfer the result to the live handle. The frame condition on the
store applies only to words below the used length.

The reader exports the offset of the store as `LuCache`.
[FvTransfer](meta/invert-flat.proof) uses it in the checked addition.
The separate required conclusion for `FvDirect` specifies six.
The proof still requires evidence for the successful operations,
word encoding, layouts, memory views and decoding. It does not prove
execution reaches the store or that the C assignment satisfies
`FvStore`.

### Early type-cache return

The early path reads `data[t+6]` twice. The first read controls
the branch and the second supplies the returned handle. The reader
requires both offsets to be six. [FhCell and FhPointer](meta/invert-early.goal)
derive the bounds and the nonzero pointer from two additions and
one flat memory view, the nonzero test and the observed return.
[FhCached](meta/invert-hit.goal) constructs
the inference with an empty path of syntax and cache edits.
The budget is accounted for separately in the entry proof below.

[FhSound and FhJoint](meta/invert-cached.goal) establish independent
typing and membership for a hit under the small and joint starting
signatures respectively. They require a reachable signature and
cache, a live syntax handle, memory views, successful address
computations and the observed test and return values. The joint
result also uses choice. It does not certify an execution of the
joint reader.

[FhDirect](meta/invert-twice.goal) proves a stronger result for
immediate reuse of a fixed primitive. It starts from the loader,
emission and store premises of `FvDirect`, a nonzero first result
and the two subsequent address computations. [FhStable](meta/invert-emitted.goal)
derives decoder stability at emission. [FhRepeat](meta/invert-repeat.goal)
transports the original inference to the result arena.
[FhReload](meta/invert-reload.goal) and [FhAgain](meta/invert-again.goal)
prove the second test succeeds and the reloaded value equals the
registered handle. This case needs no global cache reachability
assumption or separate observation of a successful hit. The two
reads use the store's immediate output vector.

### Checked addition and backing storage

[FsDirect](meta/invert-backing.goal) separates safety of the access
from the effect of the store. It takes the same primitive emission
and the input memory views. Write the maximum unsigned word as
`room + 6` and assume the used length fits in that word. With the
live row in hand, [FsBounds](meta/invert-bounds.goal) shows that the
address at offset six is below the used length and survives encoding and
decoding. [FsPlus and FsGuards](meta/invert-add.goal) construct the
sum by six successor steps and prove both comparisons in `add`.
This works for any natural `room`. Instantiating it on the host
requires the interpretation of `UINT64_MAX` and unsigned arithmetic.

The second part takes the two backing buffers, the assigned word
and preservation of other live cells. [FsStore](meta/invert-buffer.goal)
derives `FvStore` for the total views. [FsAccessFrom](meta/invert-access.goal)
uses the same computed index for the write, test and reload.
It transports the result to the word read from the output buffer.
There is no access to padding.

### Entry, dispatch and fresh primitive calls

The projection in [primread.mkt](primread.mkt) fixes the depth limit
at 2048 and exports the passing relation as `LuDepth`, the input
closure offset as `LuLoose` and the decrement as `LuCharge`.
[FgEntered](meta/invert-entered.goal) proves the depth bound, a
positive starting budget, an exact decrease by one and a zero
loose-variable count at offset three. [FgAssigned](meta/invert-physical-write.goal)
derives both the assigned word and preservation of other live cells
from a write specified by equality of encoded addresses. The proof
uses a left inverse only on the live range.

[FgPrimitive](meta/invert-synth.goal) combines the eleven registrations,
compact emission, signature history and a successful call. A nonzero
cache word requires a reachable cache and a live syntax row. For a
miss, [FgLocate](meta/invert-branches.goal) relates the physical
rule index to the loader's result. [FgWrite](meta/invert-effect.goal)
relates the returned word to the store and supplies the closure test
for an immediate second call. Given the second depth and budget tests
and subtraction, [FgRecheck](meta/invert-recheck.goal) proves that
both calls together consume two units.

[FzExec](meta/invert-dispatch.proof) describes successful branch
observations with separate temporaries for the address calculations.
It permits arbitrary results on the sort, local and sealed arms and
on the remaining alternatives when the primitive tag test fails.
[FgPriority](meta/invert-priority.goal) separates tags 1, 3 and 12
from 13. [FzPrimitive](meta/invert-executed.goal) reads the tag from
the input buffer. [FzReduce](meta/invert-dispatch.goal) rules out
the other arms and uses [uniqueness of iteration](meta/invert-fixed-sum.goal)
to identify the two cache addresses and the closure reads.

[FgFreshCell](meta/invert-fresh-cache.goal) excludes an intern hit
when the handle was absent before emission. [FzBlank](meta/invert-executed.goal)
transfers the initial zero to the backing buffer. [FzForced](meta/invert-forced.goal)
then eliminates the cache-hit exit. [FzFresh](meta/invert-fresh.goal)
gives a single rule index and output buffer witnessing the return
and store, together with inference, typing and membership for that
same result. Freshness here means absence from the old live domain.

### Arena and rule buffers in one heap

[FbSlice](meta/invert-slice-frame.proof) relates a buffer to the
heap at its live indices. The pointer starts at a natural word
position and advances by one word per element. [FbSeparate](meta/invert-slice-offset.goal)
derives distinct addresses for distinct natural indices, even with
a nonzero starting position. Given a single heap update at the
computed address, [FbAssign](meta/invert-slice-assign.goal) derives
the buffer assignment used by the earlier proofs.
[FbEdit](meta/invert-slice-edit.goal) additionally preserves the logical
rule table when its live addresses are disjoint from the arena.
Neither result reads uninitialized capacity.

[FbRun](meta/invert-slice-run.proof) describes successful observations
including the two tests in the budget subtraction and bounds for each
read. On a miss [FbDispatch](meta/invert-slice-branches.proof) uses
the first operand read from the arena to index the rule slice.
[FbReturn](meta/invert-slice-tail.goal) derives the buffer store from
a single heap update. [FbBranches](meta/invert-slice-branches.goal)
connects the returned word to the selected rule on this path.
[FbTrace](meta/invert-slice-run.goal) derives the budget bounds and
`FzExec`. [FbFresh](meta/invert-slice-fresh.goal) applies this to a
fresh primitive. Only the pre-store rule table is needed for this
call. The separate preservation result requires disjointness.

### From projected instructions to the returned type

With the `ops` argument [primread.mkt](primread.mkt) reads the same
generated C and emits seven definitions ending in `CpSynth`. These
include the failing comparisons, both cache reads, three field loads,
the ordered tag tests, the one-based rule lookup, the output check
and the store. The other tag arms are opaque. The matcher fixes
the instruction shapes and carries the variable operands and
comparisons into the projection. Its translation is trusted.

[CxCmd](meta/invert-c-machine.proof) describes commands on a heap
and a remaining budget. The observations distinguish a value, an
ordinary failure and an abort. `CxOk` excludes both failure outcomes.
[CxExit](meta/invert-c-tail.proof) identifies the final heap, budget
and returned word by substitution in any result predicate. The proofs
use an inductive [difference](meta/invert-c-diff.proof) and sum for
checked arithmetic. [CxWrite](meta/invert-c-write.goal) derives the
one-word update law from a selector that takes the new value at equal
addresses and the old value at distinct addresses. The safety checks
include [underflow and out-of-bounds reads](meta/invert-c-fail.goal),
the [depths 2048 and 2049](meta/invert-c-boundary.goal) and the
[first and last rule indices](meta/invert-c-endpoints.goal).

[CxExecuted](meta/invert-c-trace.goal) derives `FbRun` for a successful
projected primitive call after the eleven registrations, given the
tag, code range, selector, natural depth and post-state interpretation.
[CxFresh](meta/invert-c-fresh.goal) obtains the tag from the emitted
row. It derives the initially empty cell, selected rule, assignment,
budget equation, inference, independent typing and membership.
[CyPrimitive](meta/invert-c-primitive.goal) also covers an interned
handle. For a nonzero memo it requires cache reachability and syntax.

The converse construction starts with
[CyRound](meta/invert-c-twice.goal). For the specified raw field values
and layout it computes the heap after a miss, proves the next call
hits, and returns the same rule word twice. The budget goes from
`n + 2` to `n`. [CyTyped](meta/invert-c-typed.goal) types the first
result for a fresh row. [CyPrepared](meta/invert-c-prepare.goal)
derives the raw field conditions from the logical row, lookup and
memory views. [CyRegistered](meta/invert-c-registered.goal) obtains
the slot from the startup and emission proofs. It needs an empty memo,
a closed input, numeric bounds and a nonzero, closed registered type.
Both executions follow before assuming a representation of the updated
heap. Given that representation the conclusion also includes inference,
typing and semantic membership for the first call. Separately,
[CyHit](meta/invert-c-hit.goal) constructs and types the early return
for any closed live syntax row with a nonzero memo, a reachable cache,
the memory views and sufficient budget.

[CyBoth](meta/invert-c-both.goal) additionally assumes disjoint live
addresses for the arena and rule table. [CyPersist](meta/invert-c-persist.goal)
uses the concrete selector update to obtain the assignment and preserve
the rule vector. Given the image of the computed heap,
[CyResume](meta/invert-c-resume.goal) recovers a frame and the memo
representation for that heap. [CyStored](meta/invert-c-pair.goal)
transports the second claim from the reloaded cell to the same word
as the first. This gives the arena transition and both inference,
typing and membership judgments, including the second at the updated
state, without a separate assumption about cache reachability.

### Deriving the primitive output image

The following proofs discharge the output image used above. They
separate decoding a syntax graph from reading the other fields of
its physical records.

1. [DzComplete](meta/invert-d-complete.goal) constructs a decoder
   for any finite history beginning with the live zero row and
   satisfying [DzChain](meta/invert-d-chain.proof). The zero key must
   refer to live children and build `KTop` from three `KTop` values.
   Each extension preserves old keys and uses previously live children
   for new keys. The construction starts with a constant function and
   unfolds one more row per extension. It proves the equations back
   through the history. [DzUnique](meta/invert-d-unique.goal) proves
   that any two solutions agree on every live handle.
2. [DzRegistered](meta/invert-d-registered.goal) gets a live handle
   from the first registration. [DzLoadLive](meta/invert-d-live.goal)
   traces liveness back through the loader, since allocation requires
   a live child. [DzStartKey](meta/invert-d-start.goal) uses the eight
   initialized words to identify the sentinel key. [DzSource](meta/invert-d-source.goal)
   follows that key through the prefix and primitive emission.
   [DzSelect](meta/invert-d-select.goal) constructs a finite decoder
   and transfers the signature lookup to it. The loader and emission
   traces still use their original decoder. Their earlier decoding
   equations remain assumptions of the trace model.
3. [DzFrame](meta/invert-d-frame.goal) builds a zero-padded logical
   vector and a frame from the live raw words. The representation
   [DzArena](meta/invert-d-fields.proof) is a uniform law for every
   heap at the given length. It specifies the live addresses, word
   reads, three key fields, head and type slots and flag interpretation.
   It supplies no syntax decoding equations. [DzInvariant](meta/invert-d-invariant.goal)
   inverts a successful projected primitive execution. A cache hit
   keeps the heap, and a miss writes at offset six of the input row.
   [DzPreserve](meta/invert-d-preserve.goal) proves the output image
   and equality of all old live terms in both cases.
4. [DzPrimitive](meta/invert-d-primitive.goal) and
   [DzBoth](meta/invert-d-both.goal) use a supplied finite decoder.
   [DzComputed](meta/invert-d-computed.goal) constructs one for a
   miss and subsequent hit. The rule must be nonzero and closed for
   this forward construction. [DzObserved](meta/invert-d-observed.goal)
   instead starts from a successful projected call on a fresh handle
   or an empty memo. It derives the slot, returned nonzero rule, exact
   charge, closure of the input, an arena transition, and inference,
   typing and membership in the input and updated states. Its second
   typing judgment concerns the updated state. The execution of the
   second call is proved separately in `DzComputed`.

### From bucket reads and row pushes to a primitive type

The next results derive the constructor and the preserved syntax
prefix used above. The two arrays play different roles. A bucket
selects a candidate handle. The three comparisons on the candidate
row establish its key, even when several keys share one bucket.

1. [EzStore and EzGate](meta/invert-e-code.goal) equate the generated
   operands with the compact store and comparison projected from
   Makoto source. [ExSearch](meta/invert-e-scan.goal) follows successful
   searches. Each of the three possible failed comparisons reads the
   link at offset seven. A match requires all three equalities and a
   nonzero handle.
2. [EzReserved](meta/invert-e-reserve.goal) proves that a successful
   reservation preserves the initialized prefix, including growth
   that moves the buffer. [EzAppended](meta/invert-e-append.goal)
   follows the eight pushes on the resulting buffer. Under the
   stride, range and row representation laws,
   [EzAdded](meta/invert-e-added.goal) derives the write, layouts,
   key views and memo views. [ExLarger](meta/invert-e-larger.goal)
   proves that the old length names a live handle after insertion.
3. [ExLog](meta/invert-e-log.proof) records metadata changes and
   insertions. An insertion takes the link from the same bucket that
   receives the new handle. [ExFollow](meta/invert-e-followed.goal)
   derives the arena history and preserves validity of all bucket
   heads. [ExBoot](meta/invert-e-boot.goal) starts the argument at
   the two zero fills and uses the same start and end states as
   registration. [ExRoute](meta/invert-e-route.goal) derives the
   lookup or allocation case at the requested bucket.
4. [EzRealize](meta/invert-e-realize.goal) constructs the decoder at
   the returned state and restricts it to the states before the call.
   [EzSelect](meta/invert-e-select.goal) decodes the primitive there.
   Only the type handle must already be live in the loader's state.
   [EzObserved](meta/invert-e-observed.goal) joins the load through
   the memo store and proves agreement with the loader through that
   store. [EzComputed](meta/invert-e-computed.goal) constructs the
   cold and warm calls with this decoder.
5. [ExObserved](meta/invert-e-verified.goal) and
   [ExComputed](meta/invert-e-twice.goal) combine these proofs. The
   first starts with a successful projected call, the second with
   sufficient budget, disjoint storage and the closure and nonzero
   conditions. Both cover a fresh primitive or a reused primitive
   with a clear type slot. The resulting bucket heads remain valid
   across the memo update under the fixed row count in `DzArena`.

### A decoder shared by registration and commands

[FxStart](meta/invert-f-loaded.proof) binds a single arena and a
bucket array to each registration boundary. An array is indexed by
the state that owns it. The input is a zero fill and eleven
[FxCall](meta/invert-f-step.proof) traces in the order projected from
`primitives`. No initial decoder, separate cumulative registration
log, per-call cache reachability or independent `IaLoad` witness is
an input to this trace.

1. [FxInitial](meta/invert-f-initial.goal) reads the same eight
   initialized words for the key and both cache slots. It derives
   liveness of the sentinel, the one-row layout and blank memos,
   using the stride, zero encoding, field representation and
   interpretation of the zero key. [FxBegin](meta/invert-f-begin.goal)
   combines this with the zero bucket fill.
2. [FxParse](meta/invert-f-parse.goal) allows the parser to append
   rows while preserving existing memos. [FxRenew](meta/invert-f-renew.goal)
   joins the log after each further segment. It requires a proof
   that the segment preserves cache reachability for the decoder
   in use. An arbitrary edit preserving just keys and links would
   be insufficient.
3. [FxLive](meta/invert-f-probe.goal) gets the inferred handle's
   liveness from the synthesis premise with a decoder constructed
   at the end of synthesis. [FxStopped](meta/invert-f-stop.goal)
   handles two observations of `head`. A hit reads a nonzero memo
   on a live syntax row. A self-return writes the handle at offset
   five. [FxStored](meta/invert-f-store.goal) proves that every
   other live row and the type slot and link survive that store.
   The sort tag test and the flag law for that tag justify the
   new status. This does not cover recursive reductions.
4. [FxStep](meta/invert-f-step.goal) combines the segment results
   with the one-word reservation and store of the parsed handle.
   [FxThread](meta/invert-f-thread.goal) carries the invariants
   forward, then reads the states backwards with one decoder.
   [FyPrepared and FxLoaded](meta/invert-f-loaded.goal) make the
   registration proof available for every constructed decoder of
   the last registration state and build one there. This supplies
   the loader premise of [FxObserved](meta/invert-f-observed.goal)
   and [FxComputed](meta/invert-f-computed.goal).
5. The command loop may allocate new rows. [FyLater](meta/invert-f-later.goal)
   constructs a decoder after those allocations and derives its
   equations at registration. [FyLoaded](meta/invert-f-final.goal)
   replays registration with that decoder. [FyVisible](meta/invert-f-visible.goal)
   keeps the final arena in the trace even when certificate mode
   exposes only the earlier snapshot. [FySound](meta/invert-f-sound.goal)
   specializes the successful callback to the constructed decoder
   and obtains the rules and `NuPlain` or `NuCert` for the input.

The implementation still has to produce the individual logs and
call observations from execution. The parser log and `FxRead` share
endpoints, as do the subsequent arena log and `DxTrace`. The proof
does not identify their intermediate steps. The log permits any
in-range bucket, any loose and free fields, and an insertion even
if the key already exists.
The proof needs the older-child condition on prior insertions,
valid writes, and preservation of keys and links on metadata edits.
It does not require uniqueness of interned keys. Establish the
bucket arithmetic, executed loop, reservation and stores, concrete
field computations, budget and array separation from the host code.
The reader's lexical checks do not verify preprocessing or execution.

The host connection remains open. In particular, prove the raw
representation, stride and word bounds, literal zero and the inertness
of its key, disjoint allocations where required, pointer arithmetic,
the selector and decidable equality on the entire index carrier
(`DzSplit`). A general pre-existing cache hit still needs a reachable
cache. These results do not show that production C supplies these
representations or executes the projected commands.

### Rules available during registration

The intermediate premise `FxTest` has no incoming rule count.
Justifying its lookups using the completed table would be circular.
[GzRead and GzFirst](meta/invert-g-before.goal) start with the
empty vector and derive [IgDuring](meta/invert-lookup.goal) for
the prefix reached so far. [GzTest](meta/invert-g-probe.goal) uses
the decoder equations before parsing and the corresponding load to
give synthesis access to this prefix. [GzDirect](meta/invert-g-direct.goal)
uses the incoming vector and count, even if the push reallocates
the vector. [GzStep](meta/invert-g-step.goal) extends the invariant
only after replaying the current call. [GzSequence](meta/invert-g-sequence.goal)
and [GzBatch](meta/invert-g-batch.goal) prove this for all eleven
literals. [GzSound](meta/invert-g-sound.goal) uses the resulting
registration proof in the `FySound` callback.

The parser and synthesis premises in `FxRead` and `GzProbe` still
require a successful `IlParse` and an `MmInfer` in the full initial
signature under the reconstructed preconditions. The prefix theorem
justifies lookups given their `IlLookup` and load witnesses. The
implementation must still supply those witnesses. The `FyCall` premise
requires a stop scan and the numeric loop trace under the decoder,
load, reachability and rule-table conditions. Its wrapper provides
the table, but `DxTrace` has no rule-vector argument. Connecting
each executed lookup to the same vector and constructing the
recursive traces remain open.

### Head reduction and level returned by sort_of

[HzRun](meta/invert-h-run.goal) inverts a successful projected
execution. It recovers the one-unit charge, the zero loose field,
the [memo hit or store](meta/invert-f-stop.proof), and the sort
tag and level of the returned handle in the **output** heap.
[HzReady](meta/invert-h-probe.proof) requires a syntax key on a hit.
On a miss it requires a SORT input and preservation of the bucket
vector across the store. A SORT cannot select LET or APP under
the [tag representation](meta/invert-h-tags.goal). The proof
makes no assumption about what those recursive arms would return.
[HzRegister](meta/invert-h-register.goal) derives the two observations
needed by `GzCall` from this trace. [HzAdapt](meta/invert-h-adapt.goal)
carries the stride through all eleven calls before [HzSound](meta/invert-h-sound.goal)
uses the result in the main callback.

[HzReduced](meta/invert-h-reduced.goal) uses the decoder, reachability,
link and sort representation premises to prove reduction to the sort
at the returned level. [HzTyped](meta/invert-h-typed.goal) combines
this with inference for the original term. The typing and set
membership conclusions use the term decoded **before** inference.
They use the same foundational assumptions as [IlTyped](meta/loader-kind.goal).

[HzComputed](meta/invert-h-computed.goal) starts with an inference
whose result is a nonzero closed SORT with an empty head memo.
[HzFit](meta/invert-h-fit.goal) derives space for the reads from
liveness and arena bounds. [HzTwice](meta/invert-h-twice.goal)
constructs both calls for any remaining natural budget `n` with
`n + 2` representable. The first writes the handle to offset five.
The second reads it from that heap. Both return the original first
field. [HzDecode](meta/invert-h-decode.goal) establishes the decoder
equations after the write. This local theorem observes a constant
auxiliary vector and makes no claim about bucket storage. Registration
uses the real bucket observation and still needs its preservation.
Neither result derives the preceding inference from the execution
of `synth` or treats generated C as an execution trace.

### Recursive head calls and opening a binder

[KzSound](meta/invert-k-sound.goal) starts with a reachable heap and
a live syntax handle. For a successful projected head call it proves
reachability of the returned heap, declarative equality under
`KxRules`, and equality of the two denotations in the empty context.
The first term uses the incoming heap. The second uses the returned
heap, even if its base address and length changed. The model assumes
`VTheory`, the binder representation laws, a hierarchy and an
interpretation satisfying the signature. The conclusion concerns
equality. It does not assert that the input has a type.

[JzHeadCode](meta/invert-j-head.goal) exposes the guard, memo read and
three field loads. The restricted relation permits a hit at any tag.
On a miss it models the LET case and the direct return case. It has
no successful APP miss, which says nothing about the production
result of that branch. [JzLetRun](meta/invert-j-run.proof) threads the
budget and heap from opening into the recursive call. [JzJoin](meta/invert-j-join.proof)
carries the original handle through both paths before publishing the
memo. [JzStoreOk](meta/invert-j-writes.proof) derives the decoder
equations and the single cache edit from a write at offset five.
[JzInduct](meta/invert-j-tree.proof) discharges the recursive call
hypothesis in [JzSound](meta/invert-j-sound.proof).

An opened arena term need not be the syntax constructor `KSub`.
[KxOpened](meta/refinement.proof) derives the step from the declarative
opening rule and transitivity. [MrOpenModel](meta/machine.proof)
justifies the same step using the substitution theorem.
[KzOpens](meta/invert-k-opens.proof) supplies the opening premise of
`JzSound` by a second induction. [RzCode](meta/invert-k-code.proof)
specializes the successful opening branches to the projected operands.
[KzAdvance](meta/invert-k-advance.proof) derives the traversal using
the loose bound, bound index comparison, leaf case or two recursive
calls. Only the right child of a binder sees a larger depth.
[KzChildren](meta/invert-k-children.proof) uses the heap and budget
returned by the first child for the second. [KzReturn](meta/invert-k-return.proof)
handles reusing the parent as well as calling `node`. [KzSub](meta/invert-k-quote.proof)
quotes the original operands and the result of that traversal in one
environment to establish `MfGraphOpen`.
[KzExample](meta/invert-k-example.goal) constructs a successful
replacement of bound index zero at depth zero from the three
in-bounds loads and the remaining natural budget. The projection
returns the argument, preserves the heap and deducts one unit.
The example requires no hypothesis about a recursive result.

These are inductive relations on successful calls. The proofs do
not establish termination or that the generated C induces the
relations. [JzFrame and JzRoom](meta/invert-j-frame.proof) require
the current row representation and its preservation by an in-bounds
memo store. [KzLayout](meta/invert-k-layout.proof) and
[KzQuote](meta/invert-k-quote.proof) require the physical fields,
tree shapes, metadata and quoted terms to agree.
[KzAlloc](meta/invert-k-depth.proof) requires a successful node
operation to preserve prior handles and produce the requested fork.
[ZeAlloc](meta/invert-ze-alloc.goal) derives this contract given the
node, layout and safety premises below. Establishing the premises for
each live arena and connecting the two call trees to production
execution remain open.

### Application of a lambda

[NzSound](meta/invert-n-sound.goal) uses the same head induction
with an additional case for a cold application. Both recursive
calls use that combined induction hypothesis. A LET can open to a
beta redex and either recursive beta call can encounter another LET.
The proof adds no reduction rule to the machine or to the HOL reader.

1. [NzColdRead](meta/invert-n-cold.proof) exposes the charged budget
   and the function and argument handles in the entry heap.
   [NzInvoke](meta/invert-n-invoke.proof) exposes the first recursive
   call, then reads the tag and body using the returned heap and length.
2. [NzApplication and NzLambda](meta/invert-n-args.proof) recover the
   ordered terms from the two rows. [NzDistinct](meta/invert-n-distinct.proof)
   uses the constructor equations and `VTheory` to distinguish the
   tags. The syntax premise for a lambda key remains explicit.
3. [NzMove](meta/invert-n-move.proof) carries the argument to the
   returned heap. [NzReplay](meta/invert-n-replay.proof) opens the
   body there, checks the second recursive call in the heap returned
   by replacement and identifies the final cache address.
   [NzFinish](meta/invert-n-finish.proof) uses both reductions,
   the graph opening and the argument derivation to justify the write.

[NzDemand](meta/invert-n-redex.proof) asks for `MrInf` of the
original argument at the domain decoded from the returned lambda.
It is conditional on the budget, the actual first call in the chosen
recursive relation, the tag and the reduction to that lambda.
It says nothing about the value of the application. Deriving this
premise for general calls from the earlier inference or checking
trace is open. See [the counterexample](#why-a-successful-head-call-alone-is-insufficient).

[QzObserved](meta/invert-q-demand.proof) gives one sufficient condition.
For each relevant function return at the charged budget with a lambda
tag, the argument's slot at offset six in that returned heap must be
in bounds, nonzero and equal to the lambda's first field.
[QzArgument](meta/invert-q-argument.proof) reads the type pointer
and uses cache coherence. [QzDemand](meta/invert-q-demand.proof)
transports the argument to the entry heap. [QzSound](meta/invert-q-sound.goal)
uses these observations in the induction over `head`. This requires
exact handle equality. It leaves open missing entries and types
that are convertible but have different handles.

[NzExample](meta/invert-n-example.goal) spells out the row premises
for a cold application whose function is a lambda with body bound
zero. The function and argument each have a nonzero memo pointing
to themselves. [NzMemo](meta/invert-n-memo.proof) constructs both
hits, [NzZero](meta/invert-n-zero.proof) uses the actual replacement
tree, and [NzSelfTree](meta/invert-n-self.proof) transports the given
argument inference to the observed domain. The four charges are
the outer call, the function hit, replacement and the argument hit.
Starting with `n + 4`, the call returns the original argument with
`n` units left.

[NzComputed](meta/invert-n-computed.goal) proves that the only write
stores this argument at offset five of the application. It derives
reachability of the new heap, declarative equality and equality of
denotations with the argument **in the original heap**, and membership
of the application in the domain. The row observations, checked
arithmetic, representation invariants and argument inference are
premises. The example constructs a projected execution. It does
not construct the initial arena from bytes or derive a general typing
rule from equality.

### Typing the identity applied to Prop

[OzComputed](meta/invert-o-computed.goal) uses the same application
and cache observations as `NzComputed`. It replaces the argument
inference hypothesis with [two sort rows](meta/invert-o-pair.goal).
The argument has level zero, the lambda domain has level one and
the domain is closed. The decoder is required to recognize these
levels. The proof also takes an arbitrary atom label for a constant
sort table.

* [OzEntry](meta/invert-o-entry.proof) derives liveness from the APP
  and LAM rows, decodes the sorts and applies the universe rule.
* [OzLambda](meta/invert-o-lambda.proof) opens bound zero with a
  fresh local, uses its type and closes the unchanged sort to derive
  the product type of the function. [OzSkip](meta/invert-o-skip.proof)
  constructs a graph opening of the closed codomain.
* [OzCheck](meta/invert-o-check.proof) identifies the application,
  lambda and body in the entry heap. [OzApply](meta/invert-o-apply.proof)
  constructs the small application rule's function inference,
  product reduction, argument inference, comparison and opening.
  The product and the compared types are already identical here.

The conclusion includes the head execution tree, its one memo write,
reachability, the declarative judgment that the application has type
`Type`, its equality with `Prop` and the corresponding denotational
claims. There is no input typing derivation for this example.
The proof still assumes the heap invariants and observations. It
does not derive execution of `synth` from the compiled program.

The `identity_head_budget` test in [kernel.mkt](kernel.mkt) builds
the rows with `node`, calls `synth` and primes the two child memos.
It checks every arena data word after each insufficient budget
from zero through three, after success with four and the result of
a subsequent hit with one. This exercises the implementation on
one input independently of the HOL derivation.

### Inferring the type of a nested application

[SzSound](meta/invert-s-sound.goal) quantifies over call trees of
arbitrary finite depth within the runtime guards. The input term
is decoded before the call. The inferred type is decoded from the
returned handle after the final write.

1. [SzDecide](meta/invert-s-decide.proof) obtains the decision at
   offset six from successful execution. [SzHit](meta/invert-s-hit.proof)
   uses the second read and the coherent type memo. [SzMiss](meta/invert-s-miss.proof)
   accounts for the guard, one charge and all three incoming fields.
   [SzSelect](meta/invert-s-route.proof) follows the APP path past
   the preceding alternatives. Each excluded arm has no successful
   continuation in this projection.
2. [SzTrace](meta/invert-s-trace.goal) records the heaps, budgets
   and handles at each call boundary. [SzInvoke](meta/invert-s-invoke.proof)
   infers the function's type and reduces it with `head`.
   [SzPi](meta/invert-s-pi.proof) reads the product and its children
   in the resulting heap. [SzArgument](meta/invert-s-argument.proof)
   moves the saved domain across argument inference and compares it
   to the inferred type in that order.
3. [SzOpen](meta/invert-s-sub.proof) transports the codomain and
   argument through comparison and uses the replacement traversal
   to obtain the graph opening. [SzFinish](meta/invert-s-finish.proof)
   applies [SzApplyRule](meta/invert-s-rule.goal) to the original
   term. This rule allows distinct compared types. The proof needs
   a successful comparison and its contract.
4. [SzPost](meta/invert-s-post.proof) derives the logical edit from
   the physical store. [SzSaved](meta/invert-s-saved.proof) preserves
   syntax of the result, including a freshly allocated type.
   [SzAdvance](meta/invert-s-advance.goal) and [SzInduct](meta/invert-s-induct.proof)
   justify both recursive calls. [SzJudgment](meta/invert-s-judgment.goal)
   obtains declarative typing and semantic membership from the inference.

The base cases are memo hits. `SzRows` requires that the cached type
is a syntax row. [ZfRead](meta/invert-zf-read.goal) supplies this
from a type pointer invariant. `SzEquality` requires a true comparison
to preserve heap safety and supply the machine comparison trace. The proof
uses the `QzStep` fragment for `head`, including its beta observation.
It still assumes the layout, quotation, allocation, write safety,
decoder and model premises stated in the goal. Proving these facts
and building the call trees from the production run remain open.

### Two early returns from comparison

[TzSound](meta/invert-t-sound.goal) specializes the synthesis tree
to comparisons justified by [TzEquality](meta/invert-t-equality.proof).
The hypotheses include the common heap and model invariants. There
is no separate assumption that the comparison is correct. The
comparison command describes only successful true returns. Its
`McZero` result is a fixed marker for this exit.

* [TzTrace](meta/invert-t-trace.goal) recovers the depth check and
  one charge before either exit. [TzDirect](meta/invert-t-direct.proof)
  constructs a success for identical inputs at depth zero with one
  unit of budget. [TzEmpty](meta/invert-t-empty.proof) rules out any
  covered success with zero budget.
* For different handles the projection follows the short-circuit
  APP tests past the speculative loop. [TzPairRead](meta/invert-t-pair.proof)
  gives the second call the heap and budget returned by the first.
  [TzHeads](meta/invert-t-heads.proof) preserves the second input
  through the first call and the first result through the second.
  Identical result handles then justify comparison of the original
  inputs by reflexivity and the weak-head rule.
  [TzCompare](meta/invert-t-compare.proof) constructs the machine
  comparison in the final heap.

The [kernel tests](kernel.mkt) compare the identity application
with its argument in both orders, check the depth boundary and
reject equality of different sorts. `nested_application_types`
checks two nested APP misses with primed leaves. Budgets zero
through eight fail before the inner write. Eleven units suffice
for both writes, leaving only the two type slots changed. A
subsequent hit costs one. These tests exercise concrete input
cases independently of the conditional execution theorems.

### Comparing distinct application heads

[UzSound](meta/invert-u-sound.goal) takes a synthesis tree with type
hits and APP misses. It proves reachability of the returned state,
inference, declarative typing and semantic membership. Its comparison
tree admits the two early exits above and recursive APP congruence.
The input and result handles, both heaps and both budgets are part of
every call. The depth guard and budget charge apply at each level.

1. The `structural` mode of [headread](headread.mkt) checks the
   comparison prefix and follows unequal head results through the
   tag tests, both recursive calls and the APP return. It records
   the three allowed kinds, the two depth increments and the saved
   tag test. [UzCode](meta/invert-u-code.proof) checks these six
   operands. Both recursive calls pass the original try count.
2. [UzTrace](meta/invert-u-trace.goal) recovers two successful calls.
   The function handles come from the heap returned by the second
   head reduction. The argument loads use the address and length
   of the heap returned by comparison of the functions.
3. [UzFunction](meta/invert-u-stable.proof) uses the preserved row
   key to recover the APP tag and first field after that call.
   [UzMoved](meta/invert-u-moved.goal) decodes the parent there and
   transports the parent and first child back to the earlier state.
   The arguments stay in the state in which they were loaded.
4. [UzBlock](meta/invert-u-block.proof) uses the two child comparisons
   and APP congruence. [UzAdvance](meta/invert-u-step.proof) lifts this
   comparison through both head reductions. [UzInduct](meta/invert-u-tree.proof)
   closes the recursive calls and [UzEquality](meta/invert-u-equality.goal)
   supplies the depth-zero comparison used by synthesis.

The statement requires syntax for APP keys and explicitly requires
that a compact APP key cannot equal one with a different tag. The
constructor equation for a known APP tag alone says nothing about
other tags. Deriving these laws from the concrete representation is
open. The proof retains the `QzStep` restrictions on head reduction
and the earlier heap and model premises. It excludes the speculative
loop and the continuation that opens PI and LAM bodies.

The [kernel test](kernel.mkt) `structural_application_comparison`
uses an outer LET to bypass speculation. With a neutral function
and a delayed zero argument, comparison succeeds in 15 units cold
and seven with cached heads. Budgets zero through six fail on the
cached case. Changing the other argument to one returns false.
The cold neutral head path lies outside `QzStep`. The larger head
relation below includes this branch.

### Rebuilding an application after reducing its function

[VzSound](meta/invert-v-sound.goal) uses the same synthesis and
comparison rules as `UzSound`. Either operation can now call a head
tree containing a neutral application. On a cold APP the projection
reduces the function, bypasses the lambda and successor cases and
calls `node(APP, f, y)` with the returned function and the original
argument. The argument does not need its own reduction.

* [VzTrace](meta/invert-v-trace.goal) follows the call and the
  physical store. In the heap returned by `node`, each spine lookup
  encounters a non-APP tag on its first iteration. The reader checks
  the positive arities two and four, both zero returns and the fixed
  member and product comparisons that zero bypasses. The projection
  also requires the last APP test guarding recursion to fail.
* [VzBuild](meta/invert-v-build.proof) requires the node operation
  to preserve safety, supply the heap path and return a live handle
  with the requested compact key. [VzRebuild](meta/invert-v-rebuild.goal)
  decodes that key and transports the two older operands through the
  constructor call. [VzJoin](meta/invert-v-join.proof) applies the
  neutral reduction rule to the original input.
* [VzPublish](meta/invert-v-publish.proof) justifies the head memo
  using that reduction. [VzAdvance](meta/invert-v-advance.goal) adds
  the branch before induction, allowing recursive calls to mix it
  with hits, direct heads, LET and the covered beta case.

The theorem does not yet construct a trace from the kernel test
above, cover longer spines, or justify successor, projection,
eliminator and natural recursion reductions.

### From the node operation to the returned application

[WzSound](meta/invert-w-sound.goal) replaces the `VzBuild` hypothesis
with the bucket and heap observations in [WzTrace](meta/invert-w-observed.proof).
For a call on two live children it requires the incoming bucket
pointers, an in-range slot, the `ExCall` scan or insertion, safety
of the returned heap and decoding in that heap. The flag for a
zero memo must denote an empty cache.

* [WzRoute](meta/invert-w-route.proof) recovers a constructor
  execution and valid outgoing bucket pointers. On reuse,
  [WzNode](meta/invert-w-node.proof) uses the complete key comparison
  and an unchanged syntax state. On insertion, it proves that the
  children predate the new row and that the step adds no memo fact.
* [WzObserved](meta/invert-w-observed.goal) returns the heap path,
  live handle, exact application key and outgoing bucket invariant.
  [WzBuild](meta/invert-w-build.proof) supplies the part needed by
  the neutral case. No assumption about uniqueness of a hash is needed.

The last part of `structural_application_comparison` reduces a LET in
function position. With four units it caches that LET and fails before
insertion. With three more it adds one row, checks the key, loose
bound, free-local field and blank caches, and publishes the head.
Rebuilding the same key reuses that row and leaves the argument's
head memo empty.

The observation still has to be obtained from production `node`.
In particular, the proof does not derive the hash calculation,
the physical bucket addresses, the budget charge, or the successful
post-allocation heap and decoder invariants from the generated C.

### Speculative comparison and fallback

[XzSound](meta/invert-x-sound.goal) retains the synthesis, head and
bucket premises of `WzSound`. Its comparison relation records the
remaining tries and the actual Boolean result of each returning
call. [XzEquality](meta/invert-x-equality.goal) specializes the
recursive theorem to three tries, depth zero and a true return.
The entry guard still charges the caller before checking handle
identity. A trap or an absent result supplies neither Boolean result.

* [XzMeet](meta/invert-x-meet.proof) extracts a paired walk from
  the first loop when the two registers agree. The loop tests up to
  sixteen pairs of application tags. A stop with unequal registers
  resumes ordinary comparison directly.
* [XzNotApp](meta/invert-x-zero.proof) uses the sentinel's decoding
  as `KTop` to exclude an APP tag at zero. [XzAtRoot](meta/invert-x-end.proof)
  uses well-foundedness of the function edges to prove that the
  second register reaches the shared root when the first one does.
  This matters because the second loop only tests the first register.
* [XzTurnRead](meta/invert-x-turn.goal) recovers the incremented depth
  and decremented try count. On success the function handles are read
  **after** comparison of the arguments. [XzCarry](meta/invert-x-carry.proof)
  preserves the paired walk if the allocation moves.
  [XzJoin](meta/invert-x-join.proof) combines the argument comparison
  in the earlier heap with the function comparison in the later heap.
* [XzLoopSafe](meta/invert-x-loop.goal) gives a heap path on both
  exits. On a failed child the left register is still short of the
  root. [XzCheck](meta/invert-x-check.proof) resumes on the original
  operands with the **returned** heap and budget. [XzResume](meta/invert-x-resume.proof)
  transports a successful comparison back to the entry heap.
* [XzOrdinarySafe](meta/invert-x-ordinary.goal) covers immediate
  rejection at the tags, disagreement on the first fields of PI,
  LAM or APP, disagreement on the second fields of APP, and the
  earlier positive paths. False establishes preservation only.
  [XzInduct](meta/invert-x-tree.proof) discharges recursive calls
  for both results. The projection stops short of opening two binder
  bodies with a common fresh local.

The [kernel tests](kernel.mkt) exercise the boundary independently.
`speculative_spine_limit` finds the common function on step sixteen.
The cold run consumes 81 units and the cached run needs 49. Adding
one more argument triggers ordinary comparison at a cost of 121.
In `speculative_argument_mismatch` the constant function ignores
its argument. Four units leave the two different arguments cached
and the applications unevaluated. A retry with twelve succeeds.
These executions do not construct the call trees or heap assumptions
of `XzSound`.

### Comparing binders whose openings coincide

[YzEquality](meta/invert-y-equality.goal) adds a positive PI or LAM
branch to the ordinary comparison that follows the speculation tests.
Its domain comparison can itself use the enlarged comparison tree.
Only the final comparison of opened bodies must take the direct
identity return. The body handles before opening need not be equal.

1. [YzBlockRead](meta/invert-y-block.goal) recovers the saved tag,
   both domain handles, the successful recursive call and both body
   reads. The call to `fresh` uses the original left domain. The body
   reads use the heap returned by the domain comparison.
2. [YzTailRead](meta/invert-y-tail.proof) inverts the fresh call,
   two guarded `open_body` calls and the increased depth and budget
   charge of the final comparison. [YzOpenBoth](meta/invert-y-open.proof)
   uses both replacement trees and carries the first result across
   the second opening. Identity of handles then gives one opened tree.
3. [YzInjective](meta/invert-y-injective.proof) uses the two strict
   free-identifier bounds. Closing the shared tree at that serial
   recovers both original trees by `BiUndoOpened`. Determinism of
   closing identifies them. Their quotations in the incoming heap
   therefore give the same term.
4. [YzEarlier](meta/invert-y-earlier.proof) and
   [YzResult](meta/invert-y-result.proof) transport the conclusion
   back across the domain call. [YzBinder](meta/invert-y-rule.goal)
   applies the relevant congruence rule with domain conversion and
   reflexivity of the body in the extended context.

[YzSound](meta/invert-y-sound.goal) spells out the additional
representation assumptions. Equal compact keys with a PI or LAM
source must agree on the body field. Free-name metadata and a single
quotation environment must describe the old syntax. The fresh call
must preserve old rows and return a local above the free identifiers
of all previously live syntax. A recursive comparison of distinct
opened handles still needs a proof.

In [`binder_direct_comparison`](kernel.mkt) the domains are a sort
and a LET reducing to that sort. Each binder costs twelve units cold
and ten with warm heads. On the warm path, six units suffice to
consume a fresh serial. Seven allow the local row to be allocated.
Every budget below ten fails. Changing one body from the variable
to Nat gives a false comparison. The test checks synthesis of all
six terms after the cost measurements.

### Fresh local identifiers

[ZzFresh](meta/invert-z-fresh.goal) supplies the fresh-call premise
of the binder proof. It covers a successful projected `fresh` with
the LOCAL tag. Earning the identifier and constructing its row are
separate operations.

1. [ZzLimit](meta/invert-z-limit.proof) uses the subtraction and
   comparison in checked addition to prove that the successor fits.
   [ZzStep](meta/invert-z-step.goal) recovers the exact call to
   `node` on the updated heap, with the reloaded identifier, the
   original type handle and the original budget. The field update
   requires [ZzSlot](meta/invert-z-store.proof), which says that a
   representable increment preserves safety, the logical view and old
   trees. No update is assumed safe on overflow.
2. [ZzPermitCall](meta/invert-z-permit.goal) establishes that the
   call follows a checked write and the type is still live.
   [ZzObserved](meta/invert-z-observed.goal) uses an observation of
   the selected bucket and either a matching row or an append. The
   observation must also supply safety and decoding after the call.
   [ZzPointers](meta/invert-z-fields.goal) uses the dependency
   fields of a LOCAL key. Its serial is data. Only the type handle
   and the reserved zero handle need to be live.
3. [ZzNodeCall](meta/invert-z-nodecall.goal) composes the heap
   transitions and interprets the returned key as a local leaf.
   [ZzBound](meta/invert-z-bound.goal) follows occurrences of local
   leaves up either child edge. Induction over the metadata calculation
   proves that the stored free maximum is strictly below the successor
   if the old counter bounds each occurrence. This also covers rows
   with no locals when the old counter is zero.

[ZaCounter](meta/invert-za-counter.goal) proves the occurrence bound
by induction on an arena history. Its four cases are initialization
with just the reserved row, updates preserving live keys and the
counter, a checked counter write, and a single row append.
[ZaIncrement](meta/invert-za-increment.proof) preserves the bound
even when allocation subsequently fails. [ZaBorn](meta/invert-za-born.goal)
needs only the constructor operands for a new syntax row. A LOCAL
uses the current serial. A binary row uses two earlier handles.
[ZaPeel](meta/invert-za-occurs.proof) rules out occurrences in
atoms and bound indices and separates the two children of a fork.
[ZaAppend](meta/invert-za-append.proof) transports all older rows
using their unchanged keys and the tree stability law.

[ZaSound](meta/invert-za-sound.goal) expands the history rules in
the application synthesis conclusion. The quantifier over safe
heaps still requires a history witness for each such heap. The
proof also assumes the compact key interpretation, tree stability,
word representation, metadata and decoding laws. Matching the C
syntax alone supplies neither these laws nor execution traces.

### From physical operations to an arena history

[ZbHistory](meta/invert-zb-history.goal) constructs the four
transitions used in the counter proof. The input trace `ZbFlow`
describes operations on buffers, rows and the scalar counter.

* [ZbInit](meta/invert-zb-init.goal) uses the zero-filled eight-word
  data buffer obtained from [IaBoth](meta/driver-zero.proof). The
  only live handle is zero. The zero key must be outside the syntax
  keys and the incoming counter word must be zero.
* [ZbEdit](meta/invert-zb-edit.goal) derives the unchanged live keys
  from the common handle domain and preservation of the tag, operands
  and link across a memo edit.
* [ZbTick](meta/invert-zb-tick.goal) ends at the counter reload.
  [ZbPrefixOk](meta/invert-zb-prefix.proof) recovers its successful
  execution from a completed fresh call, reusing the arithmetic
  witnesses. [ZbExtend](meta/invert-zb-extend.goal) extends a trace
  up to that point without assuming a trace for the intermediate heap.
* [ZbNode](meta/invert-zb-node.proof) separates a successful search
  from a reservation followed by eight pushes and a bucket update.
  The hit case returns the old view. In the other case the proof
  obtains a fresh handle and the exact inserted row. Given its live
  handle, [ZbColumns](meta/invert-zb-columns.goal) checks the offsets
  of its three key columns against the new vector base.
  [ZbAction](meta/invert-zb-action.goal) transports the call's
  operand conditions through this readback to justify the append.

[ZbSound](meta/invert-zb-sound.goal) uses these steps for the
counter argument inside application synthesis. It still needs a
physical trace for every safe heap, including older dependencies,
the constructor's arguments, a bounded bucket and the scalar fields
that remain unchanged. Constructing these witnesses from successful
kernel execution remains open.

### Following a single bucket table

[ZcExec](meta/invert-zc-exec.goal) inverts a successful node projection.
[ZcCharged](meta/invert-zc-charge.proof) rules out an empty budget and
accounts for one unit on both paths. [ZcCode](meta/invert-zc-code.goal)
checks the order of the three projected inputs. For tag `k` and fields
`x` and `y` the selected index is
`((k * 65537 + x % L) * 104729 + y % L) % L`, with `L = 2097169`.
The proof is parametric in all three numeric literals. The reader
checks their values. [ZcIndexed](meta/invert-zc-index.goal) recovers
both products, both additions, the three Euclidean divisions and the
final strict bound. The [arithmetic rules](meta/invert-zc-arith.proof)
use repeated addition and quotient and remainder witnesses.

On a hit, [ZcLooked](meta/invert-zc-lookup.proof) follows the raw
scan from the selected head and keeps the original heap. An insertion
uses the same head for its link. It requires the append to preserve
the bucket slice up to publication. [ZcPublish](meta/invert-zc-publish.goal)
derives the new head and preservation of the other entries from the
checked write. A failed scan before an insertion is unnecessary for
this direction of the proof. The model allows duplicate keys.

[ZcHistory](meta/invert-zc-history.goal) carries both `ZbFlow` and
the table invariant through `ZcFlow`. Initialization connects reads
to the zero fill. Memo edits require unchanged heads. [ZcTick](meta/invert-zc-tick.goal)
uses separation from the counter to preserve the table through the
checked write. Each node call threads its resulting table to the next
step. [ZcTraces](meta/invert-zc-traces.goal) derives the LOCAL and APP
observations used by [ZcSound](meta/invert-zc-sound.goal). It still
requires safety and decoding at the returned heap. The projection
from execution must establish the arithmetic witnesses, chain scan
or row insertion, memory separation and correspondence of the
heap reads. Syntactic reader checks alone do not prove these facts.

### A common decoder for the safe heaps

[ZdFamily](meta/invert-zd-family.goal) selects a finite decoder before
the heap is chosen. For every safe heap with the stated physical
history, the selected decoder maps the sentinel to the top term and
satisfies the equation at every live row. The argument uses a natural
word maximum, bounded word indices, the sentinel's three empty fields
and its interpretation on three top inputs.

* [ZdDepth](meta/invert-zd-depth.proof) counts guaranteed expansions
  of the syntax keys above a finite base. A deeper fold may be used
  wherever a shallower one suffices.
* [ZdHistory](meta/invert-zd-history.goal) proves that as many
  expansions as there are rows suffice. A memo edit preserves the
  domain and keys. The counter write preserves the view. On an
  insertion [ZdGrows](meta/invert-zd-growth.proof) uses the new live
  handle to show strict growth of the row count. [ZdNext](meta/invert-zd-step.proof)
  spends one expansion to interpret the new row in the earlier arena.
* [ZdBound](meta/invert-zd-bound.goal) bounds the row count by one
  plus the maximum word value. Each row occupies at least one word.
  A larger count would put the first unrepresentable index inside the
  buffer where indices must round-trip. [ZdUniform](meta/invert-zd-uniform.goal)
  thus gives a common sufficient depth. The bound is for existence.
  Replay never expands a term once for every possible machine word.

[ZdPost](meta/invert-zd-post.goal) uses the decoder equations at
the returned safe heap. [ZdSound](meta/invert-zd-sound.goal) requires
the quotation, binary allocation, syntax reading, LOCAL and APP
safety, memo and initial judgment contracts for any finite decoder
satisfying those equations. It returns a decoder and proves reachability,
inference, declarative typing and semantic membership for that decoder.
These contracts, the input history and the synthesis tree still need
to be derived from execution.

### From a binary node call to a syntax tree

[ZeKeys](meta/invert-ze-key.goal) uses the word round trip, decidable
index equality and the tag interpretations for PI, LAM, APP and LET.
The two child handles and the reserved zero give all three earlier
dependencies. [ZeNode](meta/invert-ze-node.goal) derives the path
through memory and the resulting compact key. A hit leaves memory
unchanged. An insertion has a fresh row and clear memo fields.

[ZeGate](meta/invert-ze-gate.goal) proves equality of all three raw
columns. On a hit it follows the comparisons to the matching row.
On an insertion it uses the values pushed into the new buffer.
The proof needs no injectivity assumption on compact keys.
[ZeTree](meta/invert-ze-tree.goal) reads those columns at the final
base and selects the binary clause of the row layout.
[ZeTransfer](meta/invert-ze-result.goal) uses stability of the old
syntax along the path to recover the original two child trees.

[ZeSound](meta/invert-ze-sound.goal) uses [ZeAlloc](meta/invert-ze-alloc.goal)
to discharge the binary allocation contract in the common decoder
argument. It requires the word round trip, the LET syntax law and
`ZeSafe`, which says that a successful binary call on two seen
children in a safe heap returns a safe heap. The heap projection,
row layout and syntax stability remain premises.

### Syntax of cached types

[ZfSound](meta/invert-zf-sound.goal) supplies `SzRows` to the
application proof. For a live syntax source and an in-bounds,
nonzero read of column six, [ZfRead](meta/invert-zf-read.goal)
identifies the stored handle and obtains syntax of its row.
The typing judgment still comes from cache coherence at the input.
Knowing that a pointer denotes syntax alone gives no typing rule.

The proof uses two inductions over the same arena operations.

1. [ZfDomain](meta/invert-zf-domain.goal) shows that each live handle
   is zero or denotes syntax. The initial row is the sentinel.
   [ZfLift](meta/invert-zf-lift.goal) uses the actual key of a new
   row and preserves old keys. A bucket hit, memo edit or counter
   increment introduces no new live handle. The store rule needs
   liveness of the value. [ZfAdapt](meta/invert-zf-adapt.goal)
   extracts the nonzero guard from a successful `CpTail` and uses
   the classification to recover the stored value's syntax.
2. [ZfHistory](meta/invert-zf-history.goal) shows that every readable
   type pointer has a live syntax target. A new row has empty memo
   columns. [ZfWeak](meta/invert-zf-weak.goal) handles a write to
   column five. [ZfSix](meta/invert-zf-six.goal) obtains the logical
   type edit and key preservation from the same column-six store.
   [ZfEdit](meta/invert-zf-edit.goal) distinguishes inherited entries
   from new entries. [ZfOutside](meta/invert-zf-effect.goal) uses
   address separation to preserve the counter and every bucket head.
   [ZfErase](meta/invert-zf-erase.goal) supplies the earlier physical
   history used for the decoder and bucket table.

The representation contract `SzRoom` quantifies over writes of
any live value, including zero and expressions with loose indices.
The history therefore also permits a bounded physical write in
column six. [ZfReset](meta/invert-zf-reset.goal) rules out a readable
entry from a zero write. [ZfRaw](meta/invert-zf-raw.goal) preserves
the invariant for either class of value. This extra case makes no
claim that synthesis returned the value. The synthesis tree still
checks the nonzero and loose-count guards.

The history premise `ZfTrace` still needs the syntax of each issued
constructor key, old dependencies, a live syntax source and live
value at each write, and successful projected operations or the
explicit bounded update. The frame, disjoint addresses, write
contracts, input reachability and model assumptions remain open
at the production entry points.

### Searching a constructor bucket

[ZgProject](meta/invert-zg-project.goal) derives `ZcNode` from
`ZgNode` for an arbitrary key. [ZgProgram](meta/invert-zg-program.goal)
passes the same remainder and remaining budget through the checked
arithmetic to the lookup. [ZgExec](meta/invert-zg-exec.goal) derives
the debit, slot equation, slot bound and `ExCall` for a successful
exit. [ZgProjection](meta/invert-zg-projection.goal) supplies the
universal `project` argument of `ZfSound` given the corresponding
observation of `ZgNode` for every tuple satisfying the supplied
`node` relation. This premise has no restriction to safe heaps or
calls reached in one history.

The bucket read starts a finite [loop](meta/invert-zg-step.proof).
[ZgCode](meta/invert-zg-code.goal) identifies the tag and two child
comparisons in the generated projection. The [read proofs](meta/invert-zg-read.goal)
use the bounds of each executed load to transfer its result to the
raw data view. A mismatch at any of the
three positions follows the link at offset seven. [ZgWalk](meta/invert-zg-loop.goal)
uses induction over the loop to derive a hit or a chain of mismatches
ending in zero. [ZgDecision](meta/invert-zg-decision.goal) uses
[exclusion and uniqueness](meta/invert-zg-exclusive.goal) to rule out
any hit on an insertion and to show that all successful scans from
the same head agree. [Two forward proofs](meta/invert-zg-start.goal)
construct loop executions for an empty bucket with a successful continuation
and for an immediate match with bounded reads.

[ZgMissed](meta/invert-zg-miss.goal) extracts the length guard and
successful reservation. [ZgReserved](meta/invert-zg-reserve.goal)
preserves the chosen buffer and capacity through reuse or growth.
[ZgPushed](meta/invert-zg-push.proof) uses the second read of the
same bucket as the link, combines the [eight stores](meta/invert-zg-insert.goal)
with both layout witnesses and retains both bounds checks on publication.
[ZgUnchanged](meta/invert-zg-away.goal) derives preservation of the
bucket slice by induction over disjoint heap writes.

This result is conditional on the projection of the call. In particular,
the initial row count, data base and capacity need a connection to the
actual vector. A hit does not constrain the capacity. The miss model
takes the metadata values as parameters and models the post-reserve
bucket read on the original heap.
It requires the reservation and block writes, a view of the resulting
layout, and a sequence of writes confined to a disjoint data region.
It still needs a proof that the allocator, copy and push operations
produce these witnesses for the same execution, including when storage
moves. The length cutoff and allocation limit are separate parameters.

### Constructing an insertion from eight heap writes

[ZhNode](meta/invert-zh-node.goal) covers a zero bucket head and an
array with room for the new row. Its arithmetic premise records just
the selected slot and the remaining budget. The continuation ignores
the success callback. [ZhBound](meta/invert-zh-bound.goal) obtains
the slot bound from the remainder. [ZhThen](meta/invert-zh-then.goal)
resumes at that slot and budget. The conclusion gives a successful
`ZgNode`, the corresponding `ExCall` at this very slot and equality of
the old and new counter values.

[ZhEight](meta/invert-zh-eight.goal) spells out the eight heap
updates. [ZhEnd](meta/invert-zh-end.goal) proves the successor row
begins after the link. Each [single write](meta/invert-zh-cell.goal)
gives an `IlStore` on that slice. The same updates extend a sequence of
writes confined to the data region. [ZhFrame](meta/invert-zh-frame.goal)
uses the final heap's safety and address agreement to separate this
region from all buckets and the counter. [ZhPush](meta/invert-zh-push.goal)
derives the two witnesses required by `ZgPush` and constructs the
checked publication. [ZhKeep](meta/invert-zh-keep.goal) proves
counter preservation through the whole sequence, including publication.
[ZhReuse](meta/invert-zh-reuse.goal) constructs the reserve branch
with unchanged capacity. [ZhEmpty](meta/invert-zh-empty.goal) combines
these results with the zero-head execution. There are no allocator
writes before the eight updates in this case.

The empty-bucket proof assumes a correct pre-layout, the metadata values,
the cutoff and word bounds, and safety, address agreement and layout
at the explicitly constructed result heap. The general `ZhPush`
also permits a moved buffer given a prefix of confined writes.

### Following a chain and copying the vector

[ZiFound](meta/invert-zi-found.goal) and [ZiScan](meta/invert-zi-scan.goal)
construct a loop execution from a finite path through the physical
heap. A hit needs three equal fields. A mismatch needs only the
comparisons up to the first unequal field and the checked read of
the link at offset seven. Each hop resumes at the handle in that
cell. A miss ends at zero and resumes the insertion continuation.

[ZiBuild and ZiMoved](meta/invert-zi-build.goal) construct a forward
copy for disjoint slices. Each iteration reads the old array in the
current heap and writes the corresponding cell of the destination.
[ZiCopied](meta/invert-zi-copy.goal) proves agreement of the entire
live prefix and confinement of the writes. It suffices that no earlier
destination write aliases a later source read. [ZiSpace](meta/invert-zi-space.goal)
also handles reuse and growth in place. [ZiGrow](meta/invert-zi-grow.goal)
uses the doubling and capacity selection rules and supplies the same
copied prefix to the chosen continuation.

[ZiHead](meta/invert-zi-head.goal) proves that the second bucket read
still gives the original head. [ZiInsert](meta/invert-zi-insert.goal)
uses that read for the new link. [ZiLayout](meta/invert-zi-layout.goal)
derives the data layout just before publication from the frame for
the published heap, address separation, agreement on the destination
base and the row count. [ZiProject](meta/invert-zi-project.goal)
constructs the projected call and fresh-counter equality together.
[ZiContracts](meta/invert-zi-contracts.goal) gives these results for
the same constructor used by [ZiHistory](meta/invert-zi-history.goal)
and [ZiSound](meta/invert-zi-sound.goal). The history no longer needs
a separate counter equality at each call.

### Computing the two metadata fields

[ZjRead](meta/invert-zj-tags.goal) follows the BOUND and LOCAL
assignments before the four short-circuit tests for PI, LAM, APP and
LET. A BOUND assignment must pass the checked addition even if a
later test overwrites it. [ZjLowerRead](meta/invert-zj-lower.goal)
distinguishes application, a zero loose count, and the predecessor
of a positive count under a binder. [ZjMaxRead](meta/invert-zj-max.goal)
proves that the reloaded field is at the original offset. The chosen
word is one of the operands and its index bounds both.

[ZjValues](meta/invert-zj-values.goal) relates the result to both
children's fields in the reserved heap. The right child contributes
its adjusted loose count and unadjusted free identifier. Each is
compared with the corresponding left field. [ZjPosted](meta/invert-zj-posted.goal)
ties these exact values to the eight writes and the link read from
that same heap. [ZjOpens](meta/invert-zj-op.goal) recovers the
earlier constructor model. [ZjSound](meta/invert-zj-sound.goal)
uses the checked constructor throughout the history, substitution,
reduction, comparison and synthesis tree. It returns a decoder,
reachability of the final heap, inference, independent typing and
semantic membership in the empty environment under the stated
premises.

The safety premise is still substantive. The constructor requires
a safe input and, on insertion, safety, the incremented row count
and live addresses of the published heap. Deriving the safety
contracts for this constructor does not prove preservation of the
invariant by the C operations. The buffer model assumes successful
allocation. The new capacity recorded by the runtime must still be
connected to the selected size. The [reader](nodestore.mkt) checks
the fixed metadata instruction pattern. Justifying that reading and
the checked-word model against generated execution remains a trust
obligation. Local equations for a row also leave the global meaning
of the fields in `LzFree` and `MzRead` open. The covered synthesis
tree still needs memo hits at its leaves, initial cache coherence and
a history for every safe heap.

### Deriving histories from a single initialized heap

[ZkReach](meta/invert-zk-reach.proof) is the least predicate that
contains the initial heap and is closed under the two memo writes,
the checked fresh-counter update and issued node calls. Its definition
quantifies over predicates on heaps. The node used to generate this
set runs the metadata program with the predicate `ZkAny`, which holds
on every heap. No rule requires a derivation of reachability for its
output. A node still needs the issued key's syntax, older children,
operand observations and a successful projected operation.

[ZkHistory](meta/invert-zk-history.goal) proves the history needed
for every reachable heap by induction. Each step carries a proof that
the input was reached and a proof of the property being established.
[ZkClosed](meta/invert-zk-call.goal) derives reachability of a node's
result using its input and the issuance evidence. [ZkLift](meta/invert-zk-lift.goal)
uses the exit of the operation to identify the actual published heap.
[ZkContracts](meta/invert-zk-contracts.goal) uses that proof to supply
the earlier constructor projection and counter preservation.

[ZkSlot](meta/invert-zk-counter.goal) constructs the checked increment
from the space available for the successor. It reloads the counter
after the write. [ZkRooms](meta/invert-zk-memo.goal) derives reachability
of both memo writes. For the head cache it establishes that adding
five fits the machine bound from the round trip at the reached index.
For the type cache the direct checked store suffices. Applying the
frame at each result yields the fields used in synthesis. The
assumptions on memo writes now concern the row count, live addresses
and the nonproof flag at a head write. The counter still needs
preservation of the decoded view and the trees of existing syntax.

[ZkReserve](meta/invert-zk-reserve.goal) proves that reserving from
an empty vector can select the requested capacity. [ZkLoop](meta/invert-zk-fill.goal)
constructs the stores in increasing order. A zero-length loop leaves
its input unchanged. [ZkVectors](meta/invert-zk-vectors.goal) uses
these facts for the bucket array and the sentinel row.
[ZkOrigin](meta/invert-zk-origin.goal) obtains the initial live
handle and key observations from a one-row layout and the physical
cells. [ZkSeed](meta/invert-zk-seed.goal) constructs the initialization
witness at both the allocation limit in words and the larger arithmetic
bound used in the history. Only the initialized prefixes matter.

[ZkSound](meta/invert-zk-sound.goal) uses these results in the
application theorem. It takes a concrete initial observation of the
zeroed arrays, one row, the zero counter and the size bounds. It
requires the input heap of synthesis to be reachable. Its constructor
takes reachability of the input and the issuance premises. The earlier
universal history and separate post-call safety assumptions have been
discharged for this model.

This leaves a distinction between reaching a heap and interpreting it.
The frame, separation, cache and decoding laws must hold on the whole
generated set. A miss still requires agreement with the new row count
and destination addresses. The scalar length, capacity and allocation
base in the C vector need a representation that justifies these
observations across relocation. The initialization proof constructs a
compatible trace from the observed state. It does not establish that
each successful production initialization supplies that state. The
input's semantic cache coherence, the synthesis tree and other decoder
premises also remain to be derived from execution.

### Following the vector through reservation and publication

The [node routine](kernel.mkt) reserves room for eight more words
after a miss. [ZlReserve](meta/invert-zl-reserve.proof) records the
current capacity, the requested length and the capacity actually
selected. Reuse keeps the old capacity. Growth computes its double
as a mathematical number and tests it against the allocation limit
before it can be used. [ZlReserved](meta/invert-zl-reserve.goal)
derives a bound on the selected size and the buffer transition
used in the earlier copy proof. The model permits reallocation
in place and movement of the initialized prefix.

[ZlStep](meta/invert-zl-eight.proof) takes a pointer, length,
capacity and word heap. A successful push checks for room, writes
at the old length and increments the length. For an arbitrary
continuation, [ZlBounds, ZlEight and ZlRun](meta/invert-zl-eight.goal)
prove both directions between eight such pushes and the conjunction
of sufficient capacity and the continuation on the resulting vector.
The pointer and capacity remain fixed throughout these writes.
[ZlPosted](meta/invert-zl-post.goal) uses the metadata program,
reads the link on the relocated heap, runs those pushes in the
order extracted by the node reader and updates the corresponding
bucket. It relates the heap at return to the final vector fields.

[ZlCapacity](meta/invert-zl-op.goal) transports the old bound on
a hit and obtains the new one from the selected capacity on a miss.
[ZlQuietSteps](meta/invert-zl-quiet.goal) handles the two cache
writes, the direct type update and the counter increment. It
requires the length and capacity to be unchanged by a store into
the counter or an existing element. [ZlInduct](meta/invert-zl-induct.goal)
retains the input's reachability at each step. Together these yield
[ZlValid](meta/invert-zl-valid.goal), which proves that every reached
vector has length at most its capacity and capacity at most the
allocation limit. Individual node calls need no such input witness.

[ZlLength](meta/invert-zl-length.goal) proves that adding eight
words increases the row count by exactly one. It rules out unequal
natural row indices with equal starting offsets using strict order.
[ZlAddress](meta/invert-zl-address.goal) propagates equality at the
base pointer to the entire live slice by induction on word offsets.
[ZlLayout](meta/invert-zl-layout.goal) applies both arguments using
the frame at the input and the published heap.
[ZlBoot](meta/invert-zl-boot.goal) recovers the first row and initial
capacity bound from the two eight-word observations at entry.
[ZlLift](meta/invert-zl-lift.goal) and [ZlContracts](meta/invert-zl-contracts.goal)
derive the constructor interface used in [ZlSound](meta/invert-zl-sound.goal).

The remaining representation premise is explicit in
[ZlSeen](meta/invert-zl-post.proof). After publication the observed
base, word length and capacity must match the descriptor carried
by the execution. The word heap models array contents, bucket cells
and the counter. The eight stores alone cannot establish a change
to the vector's scalar fields. A production proof must relate these
fields to the same allocation across the call, including successful
reallocation, and show their isolation during ordinary stores.
The theorem also requires the initial observations, the frame,
the synthesis tree and the interpretation premises of the earlier
application argument.

### Deriving the initial vector state

[ZmExact](meta/invert-zm-exact.goal) proves that any successful
reservation from a vector with zero length and capacity chooses
exactly the requested size. Reuse requires a zero request. Growth
cannot select twice the old capacity because a natural successor
cannot be at most zero. [ZmRoom](meta/invert-zm-room.goal) retains
the bound on the request as well.

[ZmInit](meta/invert-zm-init.proof) starts with a projected
`IaInit` execution at the allocation limit in words. The two streams
in that execution must describe the two live slices at the return of
`initialize`, before `primitives`. The observed vector descriptor
must agree with the resulting data array. Neither the lengths, the
capacity nor the stream contents are specified numerically in these
observations. [ZmSlice](meta/invert-zm-slice.goal) uses the fill
invariant to identify the loop's exit length and prove that each
read yields the zero word. [ZmOrigin](meta/invert-zm-origin.goal)
obtains the address progression from the frame at the initial heap.
[ZmReady](meta/invert-zm-init.goal) uses these facts to derive the
zeroed bucket array, zeroed sentinel, eight-word length and capacity,
size bounds and zero counter required by the previous theorem.

[ZmSound](meta/invert-zm-sound.goal) uses this derivation in the
application proof. This is the eight-word dependent arena. The
export and joint paths have a separate eleven-word arena.

### Following the counter and both fills on one heap

[The initialization reader](initread.mkt) runs twice on the same
generated C. The default output still requires a zero counter.
The `stores` mode projects its literal and the sequence of operations
from the caller and initializer. [ZnCode](meta/invert-zn-code.goal)
requires the assignment of zero, both reserves and both loops in
that order. The reader checks the two occurrences of 2,097,169.
The theorem is universal in the number of buckets.

[ZnPair](meta/invert-zn-pair.goal) follows the counter through
reserves with zero old length. Copying an empty prefix leaves every
word unchanged. [ZnFill](meta/invert-zn-fill.proof) records the loop
index separately from the vector length. Each push checks for room
and writes at the old length. [ZnStream](meta/invert-zn-fill.goal)
uses a constant stream to witness the logical loop. This observation
alone says nothing about the heap. [ZnCells](meta/invert-zn-cells.goal)
proves by induction that every word in the live prefix has the pushed
value. [ZnBounds](meta/invert-zn-bounds.goal) obtains the lengths
and capacities from those same executions.

[ZnSeparated](meta/invert-zn-separated.goal) uses the returned data
descriptor and fullness to extend separation of live cells to the
whole allocation. [ZnKeep](meta/invert-zn-keep.goal) proves that
both fills preserve the counter and the data fill preserves the
completed bucket array. [ZnReady](meta/invert-zn-init.goal) thereby
constructs the earlier initial state, including its two read laws.
[ZnSound](meta/invert-zn-sound.goal) still assumes a matching
descriptor, address separation, the machine representation and
a successful execution of the projected commands. Recognizing
the generated text does not prove the execution premise.

### Looking up an allocation by the largest bucket head

An insertion publishes the old word length as a bucket head. A
logical scan takes the maximum of the head offsets and zero.
[ZoExists](meta/invert-zo-peak.goal) and [ZoUnique](meta/invert-zo-unique.goal)
establish existence and uniqueness of that value for a finite table
of natural offsets, including an empty table. [ZoScanPeak](meta/invert-zo-scan.goal)
derives its bound and witness from the zero and successor equations
for a scan. The scan is a proof device. The kernel still reads the
descriptor directly.

For one run, three functions of the offset supply the row count,
addresses and capacity. [ZoHeads](meta/invert-zo-heads.goal) derives
the zero bucket heads and both data dimensions from the initializer
using disjoint allocations. [ZoEntry](meta/invert-zo-entry.goal)
selects the zero entry of that history. Its premises specify the
sentinel allocation at index zero. They do not specify which index
the scan of the returned heap selects.

[ZoQuiet](meta/invert-zo-quiet.goal) proves that a store to the
counter or a live data cell preserves all bucket heads.
[ZoIndex](meta/invert-zo-index.goal) uses uniqueness to prove that
the scan result is unchanged. This gives the length and capacity
law in [ZoLength](meta/invert-zo-length.goal) and the row count
and address laws in [ZoMemo](meta/invert-zo-memo.goal). The dependent
arena has no separate proof-status column. This interpretation reads
the head and type memo words and assigns the auxiliary flag
`McEmpty` everywhere. The frame must hold for that interpretation.
[ZoSound](meta/invert-zo-sound.goal) uses these results in place of
the earlier `ZlQuiet`, `ZkFixed` and `RwZero` premises.

Separately, [ZoPosted](meta/invert-zo-post.goal) derives the published
descriptor when the old head offsets are bounded by the inserted
offset, its encoding round-trips, and the allocation history records
the resulting vector at that offset. The call tree in `ZoSound` still
uses `ZlOp` with its publication observation.

### Deriving publication from the operations before synthesis

[ZpOp](meta/invert-zp-op.proof) records two ways to complete a node
call. Both use the generated hash and budget commands and a finite
lookup path. A hit returns the existing handle and heap. A miss
records the reservation, allocation at the insertion offset, cutoff,
disjointness, and a metadata computation. The latter is specified by
[ZpMeta](meta/invert-zp-resume.proof) for every continuation on the
two computed fields. The link is read from the heap after reservation.
The resulting heap is defined by eight stores followed by the bucket
assignment. Neither the current vector invariant nor the returned
descriptor appears among the premises of a path.

1. [ZpState](meta/invert-zp-state.proof) records that the observed
   length is the maximum head plus eight, with a natural row count
   and valid capacity. [ZpInitial](meta/invert-zp-initial.goal)
   proves it for the two fills. The row-count function satisfies a
   [schedule equation](meta/invert-zp-schedule.goal) at row starts.
   The sentinel is row zero, so an all-zero table already accounts
   for eight words.
2. [ZpSame](meta/invert-zp-buffer.goal) follows the old bucket heads
   through reuse or copying and the eight new stores. The upper
   bound on every head follows from the preceding invariant.
   [ZpFit](meta/invert-zp-fit.goal) obtains the handle round trip
   from the reservation bound and the machine word range.
   [ZpCommit](meta/invert-zp-commit.goal) applies `ZoPosted` to the
   final write. It recovers the descriptor for this allocation
   and the invariant for the next operation.
3. [ZpMiss](meta/invert-zp-miss.goal) uses that descriptor to build
   the checked push and publication sequence.
   [ZpPromote](meta/invert-zp-promote.goal) derives the earlier
   `ZlOp` relation for either path. [ZpStores](meta/invert-zp-store.goal)
   transports properties of the maximum through the memo writes
   and counter update. [ZpHistory](meta/invert-zp-history.goal)
   carries the invariant and earlier reachability together by
   induction, yielding [ZpReach](meta/invert-zp-reachable.goal).
4. [ZpSound](meta/invert-zp-sound.goal) uses that induction to
   supply the heap component of `JzIn` independently of the decoder.
   The live syntax handle and semantic reachability of the input
   view are still premises. The theorem concludes inference,
   declarative typing and membership for the covered synthesis tree.

### Constructor paths inside synthesis

In `ZpSound` the history stops at the input to synthesis.
[ZqSound](meta/invert-zq-sound.goal) instantiates every recursive
relation with `ZkCall` over `ZpOp`. This includes opening a binder,
allocating a fresh local, rebuilding an application in `head` and
the recursive operations of `equal` and `synth`. All use one
reachability predicate generated by these same constructor paths.

1. [ZqSeed](meta/invert-zq-seed.goal) proves the startup facts for
   any constructor relation. [ZqBound](meta/invert-zq-bound.goal)
   extracts the allocator bound from the initializer.
2. [ZqState](meta/invert-zq-state.goal) instantiates both histories
   in `ZpHistory` with the original paths. It keeps the original call
   and takes only the resulting state invariant from `ZpPromote`.
   Separation is required only on heaps in that history.
3. [ZqLift](meta/invert-zq-lift.goal) derives the incoming vector
   bound and the corresponding `ZlOp` call for the same arguments,
   budgets, heaps and result. [ZqContracts](meta/invert-zq-contracts.goal)
   uses this fact for projection and counter preservation. It derives
   reachability of the returned heap from the original operation.
4. The synthesis proof uses those contracts to apply `ZfSound`.
   This covers type memo hits and the supported APP misses. It
   still requires live input syntax, semantic reachability of the
   input view, the decoder and frame laws and a successful call tree.

### Obtaining metadata from one execution

An insertion in `ZpOp` carries two words and a proof that the
metadata computation can return those words to any continuation.
[ZrOp](meta/invert-zr-op.proof) takes one successful run of
[ZrPush](meta/invert-zr-post.proof) on the buffer after reservation.
This includes computing the fields, loading the old link, performing
the eight pushes and updating the bucket. The exit observes the
heap, budget and handle. It has no vector descriptor component.

[ZrChain](meta/invert-zr-bind.goal) composes two operations by
retaining the intermediate word of their successful execution.
[ZrGet and ZrLower](meta/invert-zr-steps.goal) cover a checked
field read and the conditional decrement. [ZrMax](meta/invert-zr-max.goal)
keeps the chosen operand, including the repeated read on the
greater branch. [ZrPair](meta/invert-zr-pair.goal) combines these
results for both metadata fields. [ZrDispatch](meta/invert-zr-dispatch.goal)
retains the actual sequence of tag decisions. [ZrMeta](meta/invert-zr-meta.goal)
then proves the continuation property for the returned pair, using
the preliminary BOUND and LOCAL assignments even when the binary
branch overwrites them.

[ZrFields](meta/invert-zr-post.goal) identifies the row, including
the two empty cache cells, and the action on the bucket after the
pushes. [ZrPosted](meta/invert-zr-post.goal) uses the metadata result
to expose the row, link and publication. [ZrProject](meta/invert-zr-op.goal)
derives the earlier constructor path with exactly the observed
result. [ZrLift](meta/invert-zr-lift.goal) carries that projection
through the history while preserving the original operation at
each step. [ZrSound](meta/invert-zr-sound.goal) uses that same
operation for the input heap and all covered recursive calls.

### Deriving the lookup path from the loop

[ZsNode](meta/invert-zs-node.proof) starts at the budget check. Its
single successful execution continues through the hash computation,
the bucket read and [ZgLoop](meta/invert-zg-step.proof). Only a zero
handle reaches the cutoff and reserve branch. The observations are
still the exit heap, budget and returned handle.

[ZsPrefix](meta/invert-zs-prefix.goal) extracts the actual index and
post-debit budget while retaining the continuation at those values.
[ZsLookup](meta/invert-zs-lookup.goal) proves the index bound and
starts the path at the word read from the incoming bucket.
[ZsLoop](meta/invert-zs-loop.goal) instantiates the loop induction
principle with [ZsPath](meta/invert-zs-path.proof). A finite run
either reaches a matching handle with its return observation or
reaches the sentinel with a successful miss continuation. The proof
does not assume that every heap has terminating chains.

[ZsStep](meta/invert-zs-step.goal) inverts the three comparisons in
order. [ZsOne, ZsTwo and ZsSeven](meta/invert-zs-read.goal) identify
the checked field addresses. A tag mismatch skips both operands.
A mismatch on the first operand skips the second. [ZsReject](meta/invert-zs-reject.goal)
requires the checked link read in each mismatch case. A match returns
directly without that read. [ZsProject](meta/invert-zs-node.goal) and
[ZsExecute](meta/invert-zs-execute.goal) give both directions between
this run and `ZrOp` for the same parameters and observations.
[ZsConvert](meta/invert-zs-convert.goal) and [ZsSound](meta/invert-zs-sound.goal)
use the forward implication for the input history and recursive calls.

### Deriving the reserve transition

The `reserve` mode of [nodestore.mkt](nodestore.mkt) checks the
generated slot helper and its eight-word call site. It emits the
success conditions `ZtReserve` and `ZtSelect`. The capacity and the
quotient used by the helper are represented by natural indices.
The word limit remains a parameter. Its agreement with the target
size limit and element width is a production obligation.
The projection uses exact subtraction. Interpreting the generated
unsigned `limit - v->len` this way requires the incoming length
to be at most the limit before evaluating the guard. The invariant
`HvValid` in [ZrLift](meta/invert-zr-lift.proof) bounds the modeled
length by capacity and capacity by the limit. Production correspondence
must establish these bounds for the actual incoming vector.

1. [ZtGuard](meta/invert-zt-guard.goal) derives both the exact new
   length and its bound from the subtraction, comparison and addition.
2. [ZtHalf](meta/invert-zt-half.goal) uses Euclidean division by two
   to justify both branches of the half-limit check. Above that
   threshold, [ZtSelected](meta/invert-zt-select.goal) constructs a
   mathematical double only in the proof. The helper skips the
   multiplication and requests the exact length. Otherwise it selects
   the double only when it strictly exceeds the request.
3. [ZtReserved](meta/invert-zt-reserve.goal) preserves the heap, base
   and capacity on reuse. On growth, [ZtGrown](meta/invert-zt-grow.goal)
   uses the successful allocator transition at the selected size and
   proves that the row fits. [ZtInserted](meta/invert-zt-insert.goal)
   restricts separation of the full allocation to the live prefix.
4. [ZtLookup](meta/invert-zt-lookup.goal) transports the miss
   continuation through the same bucket read and cutoff. [ZtProject](meta/invert-zt-node.goal)
   recovers the earlier command. [ZtConvert](meta/invert-zt-convert.goal)
   and [ZtSound](meta/invert-zt-sound.goal) apply the result throughout
   the covered history and synthesis tree.

In `ZtSound` the projected allocator supplies [ZiMove](meta/invert-zi-still.proof).
This allows identity or a forward copy with a read separation condition.
Preserving the initialized words alone does not identify a particular
copy execution or its entire heap. [ZiBuild](meta/invert-zi-build.goal)
constructs a possible copy.

### Comparing the observed and logical heaps

[ZuView](meta/invert-zu-model.proof) requires the two heaps to agree
on the initialized data slice and a specified set of other live
addresses. The heaps use the same addresses. The model leaves spare
capacity and dead cells unconstrained.

For a successful allocation the premises are a valid returned base,
identity of the address functions or disjoint initialized slices,
separation from other live addresses, preservation of initialized
words, and preservation of the other live cells. [ZuMove](meta/invert-zu-move.goal)
constructs a logical heap with `ZiMove`. [ZuFrame](meta/invert-zu-frame.goal)
proves agreement away from the copied slice by induction on the
logical writes. [ZuModel](meta/invert-zu-model.goal) combines the
two results with agreement of the initialized words.

[ZuGrow](meta/invert-zu-grow.goal) carries the physical continuation
at the observed base and size. [ZuContinue](meta/invert-zu-cont.goal)
transports both continuations through the reserve tests.
[ZuReserved](meta/invert-zu-reserve.goal) thus recovers a logical
reserve with the same capacity and agreement on the old length.
[ZuPut](meta/invert-zu-put.goal) extends agreement to one more cell.
[ZuEight](meta/invert-zu-eight.goal) and [ZuSequence](meta/invert-zu-sequence.goal)
carry this through the eight guarded stores.

[ZuAppend](meta/invert-zu-append.goal) composes these steps for an
arbitrary fixed row and continuation. It requires the returned slice
through the new length to be separate from the other live addresses.
The logical result retains a physical post-store heap on which the
original continuation holds.

### Constructor execution on two heaps

[ZvPhysical](meta/invert-zv-node.proof) first checks the operands.
[ZciCore](meta/invert-zv-node.goal) covers the inner call after
this check. Its descriptor comes from the scan of the observed
heap. On a miss, [ZvInsert](meta/invert-zv-opened.proof)
uses the allocator observations in `ZuEffect`. The returned allocation
must have a valid base, agree with the scheduled base and capacity, and
be separate from the other live addresses through its whole capacity.
These conditions also apply when the old buffer has room. The event
premises for relocation apply only if the reserve grows the buffer.

1. [ZvScan](meta/invert-zv-scan.goal) uses agreement on all live
   buckets to identify the maximum on both heaps. [ZvDescriptor](meta/invert-zv-descriptor.goal)
   transports the address, length and capacity together. [ZvPath](meta/invert-zv-path.goal)
   follows the same collision chain on initialized words. A hit
   retains the actual return observation. A miss retains the physical
   insertion command, including the cutoff test.
2. [ZvReplay](meta/invert-zv-reserve.goal) retains the selected size,
   buffer and heap when changing a reserve continuation.
   [ZvChoose](meta/invert-zv-choose.goal) obtains a logical allocation
   with that replay property. [ZvMeta](meta/invert-zv-meta.goal)
   compares the tag cases, child levels and free identifiers.
   [ZvLink](meta/invert-zv-meta.proof) compares the saved link.
   [ZvSequence](meta/invert-zv-publish.goal) follows the eight
   stores and bucket update.
3. [ZvOnce](meta/invert-zv-once.goal) records the published heap and
   can replay the push with that precise exit. [ZvOpened](meta/invert-zv-opened.goal)
   reconstructs the logical insertion using the same allocation.
   [ZvCommit](meta/invert-zv-commit.goal) changes the agreement to
   the descriptor selected by the updated scan. [ZvRun](meta/invert-zv-run.goal)
   and [ZvNode](meta/invert-zv-node.goal) combine both lookup outcomes
   with the same hash calculation, budget debit and returned word.

[ZvHistory](meta/invert-zv-history.goal) is an induction on `ZkReach`
from a shared initialized heap. For each physical heap in this history,
it exhibits a heap reachable using `ZtNode`, proves the allocation
invariant there and relates the initialized slice and live frame.
[ZvChange](meta/invert-zv-change.goal) covers all three cache edits.
[ZvTick](meta/invert-zv-tick.goal) covers the fresh counter and its
reload. [ZvIssue](meta/invert-zv-issue.goal) transfers the syntax,
operand and age conditions before extending the logical history.

This uses a fixed set of live addresses containing the buckets and
counter. It assumes the decoded view respects agreement on that set
and the initialized slice, and assumes separation of the data,
counter and buckets on logical histories. Spare and dead cells may
differ. The proof still needs the corresponding laws for actual memory,
including locality of the decoder and the schedule for a single run.
The history result alone does not transport a recursive synthesis
derivation between these heaps.

### Reading through the returned handle

[ZwRead](meta/invert-zw-read.goal) transports a checked field read
with two continuations, one on each heap. It computes the addresses
and lengths from the respective bucket scans. The checked offset
and bounds select an initialized word, so the same word can be
passed to both continuations. [ZwResult](meta/invert-zw-result.goal)
specializes this result to returning the word directly.

[ZwCall](meta/invert-zw-call.goal) transfers a guarded call with an
arbitrary tag given a related input heap and a transfer of the
underlying constructor. [ZwFollow](meta/invert-zw-follow.goal)
takes the history from the guard, obtains a logical input from
`ZvHistory` and instantiates the transfer with `ZvNode`. It
establishes logical reachability at both ends. After the call, for
every offset and word, a successful checked read at that offset from
the returned handle on the observed heap implies the same result
on the logical heap, using the remaining budget. The two reads use
the exit descriptors, so a relocation during the call is allowed.
The theorem gives no guarantee that an arbitrary offset is readable.

### Recursive replacement across heaps

[ZyMemory](meta/invert-zy-reads.goal) proves equal lengths and
agreement on bounded reads using each heap's own descriptor.
[ZyGuard](meta/invert-zy-nodes.goal) restores the relation after
a guarded node call. The heaps may differ outside the live frame.

[ZyWalk](meta/invert-zy-walk.proof) shares the binary descent between
the two replacement modes. Only a binary row supplies the extra bound
for the second child. Its handle comes from the original row, while
the recursive call starts on the first child's returned heap and
budget. The depth stays fixed for APP and advances for the other
binary constructors. [ZyFinish](meta/invert-zy-finish.goal) then
handles reuse or reconstruction at the second child's exit.
[ZyInduct](meta/invert-zy-induct.proof) lifts this reasoning to the
whole successful call tree.

* [Opening](meta/invert-zy-step.proof) checks the loose count and
  returns the argument on a matching bound variable. The
  [wrapper](meta/invert-zy-wrapper.proof) replays the two checked
  reads in `open_body` before the call.
* [Closing](meta/invert-zy-closing.proof) compares the maximum free
  identifier in the subtree with the argument's identifier. A matching handle
  [uses the same depth word](meta/invert-zy-make.goal) for the BOUND
  constructor. [ZyTail](meta/invert-zy-tail.goal) builds the PI from
  the domain and closed body type on the heap left by closing.

[ZyStart](meta/invert-zy-start.proof) supplies a logical input from
the physical history. [ZyOpen](meta/invert-zy-open.goal) and
[ZyLambda](meta/invert-zy-lambda.goal) obtain a logical output,
preserve the returned handle and remaining budget, and transport
successful checked field reads after the call.

[ZaaSound](meta/invert-zaa-sound.goal) starts after inference of the
body type. [ZaaCarry](meta/invert-zaa-carry.proof) applies `LzSound`
to the logical tail. [ZaaObserve](meta/invert-zaa-observe.proof)
transports reachability, inference, declarative typing and semantic
membership back to the observed views. The domain comes from the
entry heap and the result from the return heap. The tree decoder
factors through the view. The loose count needs its own bound and
zero observation because closing reads a different field.

The body `u` is supplied. For each matching logical closing and PI
call the body family must justify typing under each local value and
agreement with the decoded codomain after closing. The domain judgment,
logical layout and constructor laws, live frame, allocator and model
assumptions are also premises.

### Unique names for closing

`ZaaSound` assumes unique local names on every logical history.
`ZkReach` allows counter updates and constructor calls as separate
events. Its rules alone would allow two LOCAL requests at one counter
with different type handles. Interning a triple would distinguish
these requests even though their serials agree.

[ZabHistory](meta/invert-zab-trace.proof) proves uniqueness and a
serial bound by induction on a separate trace of views and counters.
Initially the counter is zero and there are no visible locals. An
ordinary step can drop locals or preserve their handles and serials.
A step that advances the counter can also introduce one handle at the
successor serial. [ZabNext and ZabIssue](meta/invert-zab-fresh.goal)
exclude collisions with earlier serials.

[ZabSound](meta/invert-zab-sound.goal) requires this trace for the
observed entry view and counter. It transfers uniqueness to the paired
logical input using view locality. [ZabKeep](meta/invert-zab-keep.proof)
uses a constructor premise that newly visible syntax has the requested
tag. Given the LOCAL tag and serial representation and tag separation,
a non-LOCAL call can only preserve or drop existing locals.
[ZabLink](meta/invert-zab-link.proof) retains uniqueness, and the
[constructor proofs](meta/invert-zab-construct.proof) use the stronger
link for BOUND, binary nodes and PI. [ZabNames](meta/invert-zab-names.goal)
therefore supplies the handle comparison law on the heaps needed
for closing.

### From physical operations to the local counter trace

[ZacReach](meta/invert-zac-history.proof) starts at the initialized
heap. Its steps are guarded memo writes, successful non-LOCAL nodes
and successful calls of `fresh`. A fresh call includes the checked
increment, the slot reload and the node invocation. In particular a
standalone node cannot introduce another LOCAL with the same serial.
[ZacReached](meta/invert-zac-reach.proof) maps this history into
`ZkReach`, retaining the intermediate counter write.

[ZacInitial](meta/invert-zac-initial.proof) uses the initialized
sentinel and zero counter. [ZacExtend](meta/invert-zac-extend.proof)
separates a bucket hit from insertion. On insertion the live domain
can grow by only the returned handle. [ZacColumns](meta/invert-zac-columns.proof)
reads its tag and first field using the output descriptor.
[ZacGuard](meta/invert-zac-guard.proof) obtains these properties
for the guarded constructor. This argument permits duplicate keys
and does not need an assumption of perfect interning.

[ZacFresh](meta/invert-zac-fresh.proof) uses the actual reload and
the checked successor bound to identify the serial of any newly
visible variable. The trace can advance even when the call creates
no visible local. [ZacPlain](meta/invert-zac-plain.proof) rules out
new locals at other constructors by the tag. [ZacEdit](meta/invert-zac-edit.proof)
recovers the common live domain and the old keys after a memo write.
[ZacLogical](meta/invert-zac-logical.proof) combines these steps with
the projected node executions and initialization.

[ZacSim](meta/invert-zac-physical-fresh.proof) transfers the counter
prefix to a paired logical heap and resumes the node at its exit.
[ZacPhysical](meta/invert-zac-physical.proof) transports the trace
across the pair in both directions, using the view and the counter
slot in the live frame. [ZacSound](meta/invert-zac-sound.goal) now
supplies the trace, reachability and constructor tag premise to
`ZabSound` for the closing and PI calls.

### Lambda synthesis through the type cache

[ZadSound](meta/invert-zad-sound.goal) starts on a live syntax row
at the binder dispatch of a cache miss. Write `S` for this heap and
`E` for the heap returned by the final store. The theorem proves
machine inference, independent typing and semantic membership for
`d (view S) root` at `d (view E) w`. It also gives memory reachability
and the guarded operation history at `E`.

[ZadArm](meta/invert-zad-route.proof) projects the successful LAM
path of [synth](kernel.mkt). The two tests on the immutable tag
are grouped at entry. The PI continuation is excluded. The generated
code reader [synth_binder](headread.mkt) checks the original order,
including the PI test after body inference. [ZadSequence](meta/invert-zad-route.goal)
exposes the intermediate heaps, budgets and handles. Both recursive
calls check addition of one to the caller's depth. [ZadSortRead](meta/invert-zad-sort.proof)
recovers the tag and first field from the heap returned by head reduction.

[ZadTrace](meta/invert-zad-trace.proof) takes preservation of the
history by recursive synthesis and head reduction as induction
hypotheses. It derives the other steps. [ZadOpening](meta/invert-zad-opening.proof)
and [ZadClosing](meta/invert-zad-closing.proof) induct over the
replacement trees. A LOCAL is a leaf and a closing hit makes a BOUND.
Thus neither traversal can issue a new LOCAL outside `fresh`.
The history used for the closing call follows from the history at
entry to the arm.

[ZadFields](meta/invert-zad-fields.proof) recovers the LAM key and
both live operands from the paired heaps. [ZadRow](meta/invert-zad-row.proof)
identifies the original lambda using the domain read after recursive
inference and the body read at entry. [ZadEnd](meta/invert-zad-end.proof)
retains the memory path and live product handle through closing and
PI construction. [ZadWrites](meta/invert-zad-writes.proof) transports
the column-six edit to the physical heap. [ZadReturned](meta/invert-zad-result.proof)
uses the derived inference to justify that edit. [ZadFinish](meta/invert-zad-finish.proof)
transports the result through the store and back to the original term.

`ZadSound` takes the prefix path, `ZaaInput`, the local quotation and
the valuation-specific agreement of `LzBody` as hypotheses. The next
theorem supplies these facts.

### From the opened body to a type independent of the fresh local

[ZaeSound](meta/invert-zae-sound.goal) proves the same judgments about
the original term and the returned type. Its recursive premises end
at the heap `F` returned by inference on the opened body. In particular,
they do not mention the result of closing or PI construction.

1. [ZaeKids](meta/invert-zae-kids.proof) recovers both syntax handles.
   [ZaeBefore](meta/invert-zae-before.proof) follows history through the
   recursive calls. [ZaeSort](meta/invert-zae-sort.proof) reads the
   sort on the heap returned by head reduction, keeping the domain
   at the original heap.
2. [ZaeFresh](meta/invert-zae-fresh.proof) obtains the new local at
   the successor of the counter after the sort check. The logical
   LOCAL construction law can be supplied by
   [ZaeIssue](meta/invert-zae-issue.proof) given its permitted trace
   and representation premises. [ZaeBound](meta/invert-zae-bound.proof)
   and [ZaeOlder](meta/invert-zae-older.proof) bound every local in the
   original body by the old counter. Row metadata then places the
   maximum free identifier strictly below the new serial.
3. [ZaeOpen](meta/invert-zae-open.proof) verifies substitution and the
   loose index bound. [ZaeLink](meta/invert-zae-link.proof) returns
   the path to the physical heaps. [ZaeInput](meta/invert-zae-input.proof)
   transports the domain facts to `F`.
4. [ZaeClose](meta/invert-zae-close.proof) uses uniqueness from the
   history at `F`. [ZaeFamily](meta/invert-zae-move.proof) transports
   the recursive typing family to the heaps used by the logical proof.
   [ZaeAcross](meta/invert-zae-across.proof) then proves that each
   chosen valuation gives the same closed type as the original decoder.

This branch still assumes a closed domain, domain inference and head
reduction, the body path, a visible body type with zero loose indices,
and [MzFamily](meta/invert-m-family.proof). For each value of the
local, that family must supply a decoder, an environment agreeing away
from the serial and a derivation under the local typing hypothesis.
The entry history, recursive preservation, frame, representation,
constructor and model laws remain explicit. Production execution must
still supply these premises and the successful branch projection.

### Typing a body under a fresh local

[ZafSound](meta/invert-zaf-sound.goal) concerns a successful projected
LAM call with a zero type memo. The conclusion relates the original
root in `S` to the returned handle in `E`. It includes the final
history, reachability, rule-based inference, independent typing,
semantic membership, the inference path and a live syntax row for
the result. These are conditional on the model, representation,
entry history, recursive call and projection premises in the goal.

1. [ZafMiss](meta/invert-zaf-run.proof) passes the budget after the
   debit and the three fields read on the miss to the arm. The two
   recursive calls also start with the guard and memo probe.
   [ZafDomain](meta/invert-zaf-domain.proof) uses the domain call's
   loose-count test to derive closedness in the entry heap. A zero
   loose count permits free locals.
2. [ZafTyped](meta/invert-zaf-across.proof) quantifies over values
   and quotations of just the opened term and its inferred type. The
   typing rules may use the hypothesis that the selected value has
   the domain type. [ZafHere and ZafApart](meta/invert-zaf-env.proof)
   construct the updated environment using pairing, separation and
   union under `VTheory`. [ZafRequote](meta/invert-zaf-requote.proof)
   constructs new quotations by induction on existing ones.
   [ZafAcross](meta/invert-zaf-across.proof) uses agreement off the
   serial to open in the updated environment and close back into
   the original one. [ZafViews](meta/invert-zaf-views.proof) moves
   the judgments across the paired heaps. This removes the need
   to supply a new decoder on all heaps for every value.
3. [ZafChild](meta/invert-zaf-child.proof) applies the recursive
   premise at the actual return. [ZafReturn](meta/invert-zaf-return.proof)
   distinguishes a typed hit from an arm that produces a visible,
   typed result before the final write. On a miss,
   [ZafExit](meta/invert-zaf-exit.proof) uses the successful tail
   guards to recover the zero loose count.
   [ZafFinish](meta/invert-zaf-finish.proof) carries the lambda
   judgment across the PI result's memo write.

[ZafLocal and ZafOld](meta/invert-zaf-local.proof) derive the scoped
judgment for the fresh variable and for older, independently typed
rows. [ZafLet](meta/invert-zaf-let.proof) and
[ZafApp](meta/invert-zaf-app.proof) compose such judgments. Application
still needs the head and comparison judgments under the hypothesis.

#### A first write and a repeated read

[ZafCache](meta/invert-zaf-cache.proof) requires every readable type
pointer to have a visible target with zero loose count. It also
relates the two trees by a supplied predicate. For a fresh local,
[ZafFor](meta/invert-zaf-expose.proof) requires the typing part only
when the source tree is that local. A memo for an earlier binder
can therefore survive without justifying a new use of its hypothesis.
[ZafLift](meta/invert-zaf-lift.proof) handles the stronger case where
all previous cached pairs are independently typed and predate the
serial.

[ZagSound](meta/invert-zag-sound.goal) takes two successive successful
calls at one root. The first uses the LOCAL/SEALED arm with a tree
identified as the fresh variable. The second can have any arm.

* [ZafBefore](meta/invert-zaf-before.proof) bounds local occurrences
  by the free maximum. Given that every cached source predates this
  serial, [ZafCold](meta/invert-zaf-cold.proof) initializes the
  restricted invariant. [ZagEmpty](meta/invert-zag-empty.proof)
  rules out a nonzero first read. Such a word would give a pointer
  whose source both predates and names the fresh serial.
* [ZafLeafRun](meta/invert-zaf-leaf.proof) handles both paths at a
  local. [ZafLookup](meta/invert-zaf-lookup.proof) reads a cached
  judgment through the paired frame. On the miss,
  [ZafScope](meta/invert-zaf-scope.proof) checks the loose field
  before the store. [ZafWrite](meta/invert-zaf-write.proof) applies
  the single-store representation law and preserves the invariant.
* [ZagRepeat](meta/invert-zag-repeat.proof) reads the written value
  at the same address. Its nonzero value forces the second hit. The
  return is the original second operand, and every predicate of the
  heap survives the hit. The budget is separate from the heap.
  [ZagKeep](meta/invert-zag-keep.proof) separately proves preservation
  of the restricted invariant on a write to an older source. The
  two-call theorem has no intervening write.

The two-call proof assumes the paired frames and read laws, stable
trees, a valid domain declaration older than the local, the cached
source bound, the store law and an unchanged memo address. It
establishes typing under the local hypothesis.

#### Preserving the local hypothesis in memory

[ZahBasis](meta/invert-zah-hit.proof) restricts the interpretations
of the machine rules to those typing the selected value at the
domain type. [ZahWeaken](meta/invert-zah-weaken.proof) transports
new type, head and positive comparison entries along an implication.
This lets [ZahStep](meta/invert-zah-step.proof) and
[ZahEnter](meta/invert-zah-enter.proof) replay a base history in the
restricted interpretation with the same decoder. This implication
goes from base reachability to reachability under a hypothesis.

[ZahSound](meta/invert-zah-sound.goal) assumes reachability under
the hypothesis at entry, the two quotations at the chosen valuation,
the post-store decoder law, a paired frame at the second call and
the premises of `ZagSound`. It derives a path through both calls,
final reachability, a concrete type pointer to the returned handle
and a derivation of that handle's type judgment at the final heap.

* [ZahEdit](meta/invert-zah-edit.proof) identifies the edit from the
  guarded miss. [ZahStore](meta/invert-zah-store.proof) admits a
  type entry using the local derivation in the heap before the write.
  It never appeals to the entry being added.
* [ZahTrack](meta/invert-zah-track.proof) derives the memory path
  and preserves the root's immutable syntax key. The nonzero second
  read yields a type pointer by [ZahPoint](meta/invert-zah-point.proof).
  [ZahHit](meta/invert-zah-hit.proof) eliminates that pointer with the
  same rule interpretation and local hypothesis. The hit preserves
  the heap, so these facts hold at the final return.

The `MmPath D KNil d` premises of `ZafNew` still require preservation of
the base memory invariant. With base reachability, a new memo for
the variable would then give unconditional typing by `MmTypeHit`.
The hypothesis for a fresh variable cannot in general be discharged
that way. The scoped path in `ZahSound` cannot simply be supplied
as the base path in `ZafCases`.

#### Type memos under nested binders

[ZaiUnder](meta/invert-zai-base.proof) types a term under a condition
on the inference relation. Pushing a variable adds the judgment that
its value has the domain type. [ZaiLam](meta/invert-zai-lam.proof)
discharges that one judgment in the lambda rule. At a fixed decoder,
[ZaiStack](meta/invert-zai-stack.goal) transports a history through
a push, specializes a covered result for a store, and recovers
typing from a later pointer under the extended hypothesis.

To handle a return to the outer scope, use [ZaiValid](meta/invert-zai-world.proof)
as the predicate on each type memo in `ZafCache`. A table assigns a
domain tree to each local serial. A world supplies a valuation and
evidence for every allowed serial. Its domain uses only earlier
allowed locals and the variable has that domain type under the
current hypotheses. In every such world covering the source tree,
the memo must also cover its result and give typing for every
quotation of the pair. An out-of-scope source may remain in the
cache without giving an unconditional judgment.

* [ZaiExtend](meta/invert-zai-extend.proof) retains earlier declarations,
  changes the valuation at the fresh serial and adds the domain.
  [ZaiReturn](meta/invert-zai-return.proof) transports coverage through
  opening and closing. It derives coverage of the closed result in
  the original scope. This step needs no inhabitant of the domain.
* [ZaiLambda](meta/invert-zai-lambda.proof) uses the same table for
  both recursive judgments. [ZaiIdentity](meta/invert-zai-identity.goal)
  specializes it to the identity on a domain `B`, deriving the body
  judgment and returning `Π (_ : B), B` from the domain hypotheses.
* [ZaiLocalRun](meta/invert-zai-localrun.goal) covers a memo hit or
  a guarded store given local syntax and the matching table entry.
  It does not type arbitrary sealed constants on the shared arm.
  [ZaiBinder](meta/invert-zai-binder.proof) handles a hit directly.
  On a miss it follows the projected LAM sequence.
  [ZaiPull](meta/invert-zai-pull.proof) uses each recursive call's
  input tree at entry and its returned tree and loose count at exit.
  The proof joins the heap prefixes, checks the typing rule and
  [carries the invariant through the store](meta/invert-zai-saved.proof).
* [ZaiSound](meta/invert-zai-sound.goal) applies the result in the
  empty world. Zero loose bound indices alone would allow free
  locals. The source must have **no local occurrences**. Given that
  fact, the input and output quotations and the model assumptions,
  [ZaiRoot](meta/invert-zai-root.proof) derives `MrInf`, `KxHas` and
  membership in the denotation of the returned type.

The `cases` premise of `ZaiSound` supplies the domain and opened body
results, the contextual sort reduction, the intermediate heap
and cache facts, and [the syntax and quotation witnesses](meta/invert-zai-fields.proof).
These include agreement between the table entry at the incremented
serial and the actual domain. The theorem also needs the initial cache,
frame, read, store and syntax stability laws. It does not assume
`MmPath` for the body. No theorem here derives these execution
premises from an accepted file.

#### Recovering local domains from the heap

In [kernel.mkt](kernel.mkt), `fresh` increments the counter and calls
`node` with a tag, the new serial and the domain handle. For a local at
handle `a`, the serial is at `a+1` and the domain handle is at `a+2`.
The proof derives a single table of domain trees for all the nested
calls leading to the terminal heap.

1. [ZajReach](meta/invert-zaj-reach.proof) obtains the counter trace and
   the guard on a physical heap from its `ZacReach` history.
   [ZajTrace](meta/invert-zaj-trace.proof) starts with a constant
   sentinel function. [ZajIssue](meta/invert-zaj-issue.proof) updates
   it at the new serial. Every earlier local has a strictly smaller
   serial, so its handle is unchanged. This argument needs no choice
   principle. It makes no claim about the contents of unused slots.
2. [ZajTable](meta/invert-zaj-table.proof) reads the right pointer
   of each indexed row and quotes its target in the terminal heap.
   [ZajAt](meta/invert-zaj-at.proof) transports the result to two
   prefixes. The local can be seen in one heap and the domain in
   another, even before allocation of the local.
3. [ZajBuckets](meta/invert-zaj-buckets.proof) derives bucket liveness
   for reached logical heaps. [ZajRow](meta/invert-zaj-fresh.proof)
   recovers the exact key on both a bucket hit and an insertion.
   [ZajPermit](meta/invert-zaj-permit.proof) specializes this result
   to a guarded LOCAL call. [ZajLift](meta/invert-zaj-lift.proof)
   transfers it to the physical call. [ZajDomain](meta/invert-zaj-domain.proof)
   then identifies the table entry at the incremented serial with
   the caller's domain tree.
4. On a LOCAL miss, [ZajTagged](meta/invert-zaj-physical.proof)
   reads the serial and domain at the paired vector address.
   [ZajLocal](meta/invert-zaj-local.proof) uses them for the store.
   [ZajBinder](meta/invert-zaj-binder.proof) follows the LAM miss past
   the second recursive result, closing, PI creation and the store.
   Its terminal heap may be later than the return of this particular
   lambda. [ZajWrites](meta/invert-zaj-writes.proof) proves the edit at
   offset six from the bounded write and the two heap views without
   using an unconditional typing judgment for the stored row.
5. The declaration checks offset four of the value and its type.
   [ZajGate](meta/invert-zaj-gate.proof) transfers this zero read for
   one root. A maximum of zero could still allow serial zero.
   [ZajNoLocal](meta/invert-zaj-empty.proof) proves positivity of all
   local occurrences from the trace and syntax layout. The combination
   proves empty coverage. [ZajRun](meta/invert-zaj-run.proof) uses this
   fact at entry and constructs the domain table at exit.

[ZajSound](meta/invert-zaj-sound.goal) yields inference, declarative
typing and semantic membership given the projected call and its
premises. It still needs histories at entry and exit, the observed
zero at offset four, the arena and quotation laws, both quotations
and the foundational model. For each table agreeing with the exit
rows, `children` requires the incoming type cache and
[ZajCases](meta/invert-zaj-binder.proof). On a miss these include both
recursive results, contextual sort reduction, intermediate heap
prefixes and cache preservation, and [the remaining syntax facts](meta/invert-zaj-fields.proof).
[ZajSort](meta/invert-zaj-sort.proof) discharges the reduction for
a quoted sort atom. General head reduction remains open.

### Recursive synthesis of sorts, locals and lambdas

[ZakRecursive](meta/invert-zak-recursive.goal) starts from a
successful call to a projection of `synth` in
[kernel.mkt](kernel.mkt). Its conclusion combines `MrInf`,
declarative typing under every `KxRules` relation and membership
of the denotation in the returned type at every empty environment.
The theorem keeps the model, signature, both quotations and
representation assumptions explicit.

1. [ZakLayer](meta/invert-zak-layer.proof) tests SORT, then LOCAL,
   then takes the guarded LAM path. Every recursive call re-enters
   the depth, budget, loose-count and memo checks. [ZakGuard](meta/invert-zak-guard.proof)
   and [ZakLam](meta/invert-zak-lam.proof) prove that adding recursive
   successes preserves the existing runs at the same heaps, handles
   and budgets. This proves monotonicity. [ZakFixed](meta/invert-zak-fixed.proof)
   intersects the relations closed under one step. The two directions
   of the fixed point equation are theorems. [ZakProject](meta/invert-zak-project.proof)
   uses unfolding and [ZakSplit](meta/invert-zak-switch.proof) to
   obtain the actual branch on a miss. A hit needs no branch.
2. [ZakEmpty](meta/invert-zak-empty.proof) rules out readable type
   pointers in the sentinel row. [ZakParse and ZakStart](meta/invert-zak-start.proof)
   propagate that result through the supplied `FxOnly` allocation
   trace. A `ZakPrep` history consists of memory edits that may clear
   a type slot and may change other caches. Each nonzero type pointer
   at the end was already present at the start. [ZakCarry](meta/invert-zak-carry.proof)
   transports the source and target along the preserved rows.
3. [ZakStep](meta/invert-zak-step.proof) uses [reverse induction](meta/invert-zak-induct.proof)
   on numerical depth. [ZakDepth](meta/invert-zak-memo.proof)
   extracts the inclusive bound of 2,048 from a successful guard.
   This justifies invoking the induction hypothesis at the successor
   depth. The hypothesis covers the exact child runs, including their
   debited budgets. A hit uses the entry cache. On a miss,
   [ZakLocal](meta/invert-zak-local.proof) uses the terminal domain
   table. [ZakRaised](meta/invert-zak-raise.proof) recovers the strict
   bound of 128, successor allocation and subsequent store. Given the
   [level encoding](meta/invert-zak-code.proof) and two quoted atoms,
   [ZakUniverse](meta/invert-zak-universe.proof) derives sort ascent.
4. [ZakBinder](meta/invert-zak-binder.proof) applies the induction
   hypothesis to the domain and opened body. [ZakFork](meta/invert-zak-fork.proof)
   derives heap growth before asking for an entry cache. It uses the
   final store to connect both child exits to the terminal table,
   then threads the cache from the domain to the body and through
   closing. Neither child has access to the parent's later type
   write. [ZakRun](meta/invert-zak-run.proof) takes the final heap
   itself as the terminal heap. [ZakSound](meta/invert-zak-sound.proof)
   supplies the memory and history lemmas for the physical arena.

**Remaining assumptions.** The caller supplies a mark on executions
and proves it for the root. [ZakData](meta/invert-zak-project.proof)
requires representation facts for each successful marked miss.
The LOCAL target must be visible. [ZakRead](meta/invert-zak-universe.proof)
requires the SORT allocation history and its correspondence to two
quoted universe levels. [ZakLinks](meta/invert-zak-binder.proof)
requires both child marks, intermediate heap facts, edit histories,
a domain type already quoted as a sort atom, and [the binder syntax,
opening and closing witnesses](meta/invert-zaj-fields.proof).
These premises contain no child typing judgments. Deriving them,
the parser trace, the two physical histories and the root guard from
one successful execution remains open. The projection omits the other
miss branches, including SEALED, PI and APP. This theorem does not
establish either full acceptance path or joint replay.

### Recursive synthesis of dependent products

[ZalRecursive](meta/invert-zal-recursive.goal) extends the projection
to SORT, LOCAL, PI and LAM in any nesting order. For a successful
marked call with the stated hypotheses, the conclusion gives
`MrInf D KNil x0 t0`, typing in every relation closed under
`KxRules D`, and membership of the interpretation of `x0` in that of
`t0` at every environment equal to the empty environment. The root
term and result must both have the supplied quotations.

1. [ZalLayer](meta/invert-zal-layer.proof) uses one least fixed point
   for both binder branches. Its monotonicity proof transports the two
   child calls through the guard, retaining their heaps and budgets.
   [ZalCases](meta/invert-zal-layer.goal) unfolds a successful miss.
   [ZalStep](meta/invert-zal-step.proof) deals with hits and depth
   induction separately, so [ZalDispatch](meta/invert-zal-dispatch.proof)
   only has to handle the four miss branches.
2. [ZalSequence](meta/invert-zal-arm.goal) exposes the successful PI
   path in order. Infer the domain and read its sort level `u`. Create
   a local, open the body and infer that opened term. Read the second
   sort level `v`, allocate the result and save its handle. Both
   recursive calls have successor depth. The projection groups the two
   tests on the immutable tag at entry. [The generated-code reader](headread.mkt)
   checks the actual second tag test after inferring the body. It
   follows the second `sort_of`, both comparisons and branches, the
   `node(SORT, w, 0)` call and the assignment to `out`. Recognizing
   this code leaves its execution correspondence to be proved.
3. [ZalChoice](meta/invert-zal-choice.goal) derives the level selection
   and the node call for the **same word**. The test chooses `u` when
   `v != 0 && u > v` and `v` otherwise. [ZalHigh and ZalLow](meta/invert-zal-level.proof)
   transport this comparison to universe cuts using a `ZakCode` for
   each word. They use the natural number assumptions and [UvFree](meta/levels.proof),
   which separates zero from successors and makes successor injective.
   The resulting `MlSelect` and the bounded second level give
   [MlLevel](meta/locals.proof), including the zero codomain case.
4. [ZalFamily](meta/invert-zal-family.proof) opens the body for each
   local value in the extended context. [ZalForm](meta/invert-zal-form.proof)
   applies the small product rule, and [ZalQuote](meta/invert-zal-quote.proof)
   transports the returned sort atom to the current valuation.
   [ZalProduct](meta/invert-zal-product.goal) combines them into a
   cache entry valid under every world covering the product.
   [ZalBinder](meta/invert-zal-binder.proof) derives both recursive
   results, threads the cache and proves the postcondition of the
   final write. [ZalRun](meta/invert-zal-run.proof) recovers the
   empty-context judgment. [ZalSound](meta/invert-zal-sound.proof)
   supplies the physical memory and history lemmas.

**Remaining assumptions.** [ZalData](meta/invert-zal-dispatch.proof)
requires the representation facts at each marked miss, including
child marks, the intermediate edits, local and syntax rows, level
codes and quotations. In particular, [ZalSyntax](meta/invert-zal-fields.proof)
requires both inferred types to be quoted sort atoms. The executable
accepts a type whose head reduces to a sort as well. The next section
derives [ZaiSort](meta/invert-zai-domain.proof) from a reduction trace
under every relevant valuation, including the extended context.
For example, the [kernel test](../../examples/learn-reciprocity/kernel-test.sh)
accepts `(def ReducedBody Prop (Pi P ((fn X Type X) Prop) P))`. The
opened body is a local whose type is an application. Its head reduces
to `Prop`. This example falls outside the sort-atom premise.

The arena and parser hypotheses, entry and exit histories,
root guard, model and signature assumptions of the preceding theorem
also remain explicit. A concrete layout must justify syntax for both
children of a binary node. Mere liveness can include the sentinel.
The other synthesis branches, comparison, both full acceptance paths
and joint replay remain open.

### Contextual head reduction in binders

[ZamRecursive](meta/invert-zam-recursive.goal) uses the same recursive
synthesis program as `ZalRecursive`. It allows the inferred types of a
product's domain and opened body and a lambda's domain to be expressions
that reduce to sorts. Under the hypotheses below it derives inference
in the empty context, typing for every interpretation satisfying
`KxRules` and membership of the term in its type in the model.

1. [ZamSortRead](meta/invert-zam-view.proof) inverts a successful
   projected `sort_of`. It recovers the call to `head` at depth zero,
   the returned handle, its SORT tag and the level read from its row
   in the exit heap. [ZamEvidence](meta/invert-zam-sort.proof)
   requires a quoted sort atom there and a finite reduction trace
   for this particular input, output, budget and pair of heaps.
2. [ZamReduce](meta/invert-zam-reduce.proof) uses induction on this
   trace. Its [invariant](meta/invert-zam-open.proof) quantifies
   over contexts, valuations and sets of available locals compatible
   with the domain table. Given a covered and quoted input, it derives
   a covered and quoted result and the head judgment in that same
   context. This permits a sort read under the newly introduced local.
3. [ZamAdvance](meta/invert-zam-layer.proof) handles identical syntax,
   a beta step, a let expansion, rebuilding an application after
   reducing its function, and memo reuse. On a beta miss,
   [ZamCollect](meta/invert-zam-collect.proof) inverts the projected
   application path to obtain the function call, LAM tag, body opening,
   resumed call and write to offset five. [ZamResume](meta/invert-zam-resume.proof)
   recovers the opening and continuation for a let. The representation
   witnesses for [beta](meta/invert-zam-cold.proof) and
   [let](meta/invert-zam-let.proof) are indexed by these operations.
   A hit requires a nonzero memo read and a subtrace on the same handles
   with matching syntax. The head judgment uses these syntax
   equalities. A trace alone does not imply that the heap was
   unchanged or that the budget was charged. The next section
   checks the reads and derives the subtrace from a history of calls.
4. [ZamOpen](meta/invert-zam-open.proof) transports opening to the
   current valuation. [ZamArgument](meta/invert-zam-arg.proof) derives
   argument typing for a sort with its successor level or a local
   with its domain in the table. [ZamBetaTree](meta/invert-zam-beta.proof)
   combines the two recursive judgments with opening and argument
   typing. [ZamReadAtom](meta/invert-zam-view.proof) identifies the
   result by uniqueness of quotation, yielding the required
   [contextual sort judgment](meta/invert-zam-sort.proof).
5. [ZamBinder](meta/invert-zam-binder.proof) uses both sort reads in
   the product rule. [ZamFields](meta/invert-zam-fields.proof)
   retains quotations of the original inferred types.
   [ZamLambda](meta/invert-zam-lambda.proof) uses the domain read in
   the lambda rule. [ZamDispatch](meta/invert-zam-dispatch.proof)
   links both to the previous induction over SORT, LOCAL, PI and LAM.

For the inner application in `ReducedBody`,
[ZamReduced](meta/invert-zam-reduced.goal) derives the head judgment
for `((fn X Type X) Prop)` in any context.
[ZamIdentity](meta/invert-zam-identity.goal) proves the corresponding
judgment on the syntax tree at any finite level, given the constructor
tags and quotations of the two atoms at consecutive levels. Checking
the entire declaration also requires application synthesis.

**Remaining assumptions.** [ZamData](meta/invert-zam-dispatch.proof)
supplies the facts at marked calls for every table satisfying
`ZajDomains` in the terminal view. In particular the evidence above
must still be constructed from executed head calls, including the
opening, syntax preservation, rebuilding and cache history. General
beta arguments and other head computations such as recursors remain
open. The hypotheses on the arena, parser, marks, declaration guard,
entry and exit histories, root quotations, foundations, hierarchy and
constants remain explicit. No end-to-end result follows yet for either
input format or their joint replay.

### Head-cache history

[ZanSort](meta/invert-zan-sort.goal) derives the contextual head
judgment at the level read by a successful `sort_of` when the input
has a nonzero head memo. Its required conclusion spells out the
projected guard, the two reads and the judgment for every compatible
context, valuation and interpretation of the inference rules.
It requires no reduction trace for the current call.

1. [ZanBoot](meta/invert-zan-boot.proof) uses the initialization of
   the data vector. The only live row is the sentinel and its cleared
   key cannot be syntax. No readable head pointer exists.
2. [ZanLog](meta/invert-zan-history.proof) indexes a finite sequence
   of edits by its ending heap and a relation on recorded calls.
   It starts with the empty relation. An edit that cannot publish a
   nonzero head result leaves the relation alone. A head store
   extends it with a call ending in that edit's exit heap. The event
   includes the two handles, the depth, both heaps and both budgets.
   [ZanPost](meta/invert-zan-post.proof) proves that the new entry is
   available and all previous calls remain recorded.
3. [ZanHistory](meta/invert-zan-history.goal) proves by induction
   that every readable nonzero head pointer has a producer in this
   relation. [ZanEdit](meta/invert-zan-edit.proof) distinguishes an
   inherited pointer from a new write by applying `McSetPointer`
   to the head field. [ZanMove](meta/invert-zan-move.proof) and
   [ZanCarry](meta/invert-zan-carry.proof) transport both syntax
   trees and the liveness of the returned handle across the edit.
4. [ZanRead](meta/invert-zan-read.proof) inverts the projected
   guard and memo reads. The miss continuation is arbitrary because
   the nonzero test rules it out. [ZanPointer](meta/invert-zan-pointer.proof)
   identifies the word at offset five in the current allocation.
   [ZanLookup](meta/invert-zan-lookup.proof) recovers the recorded
   producer and the return observation on the unmodified heap.
5. [ZanHit](meta/invert-zan-hit.goal) uses the producer's original
   depth, heaps and budgets. [ZanGrow](meta/invert-zan-grow.proof)
   builds the new trace using the current call's own depth and budgets.
   The atom decoding hypothesis applies only to syntax handles with
   the observed SORT tag and payload. [ZanEvidence](meta/invert-zan-evidence.proof)
   supplies `ZamEvidence` in this case. [ZanSort](meta/invert-zan-sort.proof)
   specializes the frame to the entry heap and applies `ZamSort`.

**What the log assumes.** Each recorded store requires its matching
projected call and a trace for that producer. The log also requires
the input and result handles to denote syntax, the input view to
be a prefix of the output view and the corresponding edit facts.
The record identifies a producer within the supplied history. It
does not establish that an arbitrary production run has such a
history, that the producer started at a particular point in that
run or that the call was the most recent possible writer.
In particular, `ZanLog` relates the producer's entry `A` to the
exit `E` by a prefix. It does not connect `A` to the heap `H`
immediately before the store. `ZanHead` leaves the miss continuation
arbitrary. The following result supplies the missing store and
execution links for a restricted miss continuation.

### Cache history from projected execution

[ZapSound](meta/invert-zap-sound.goal) proves that a successful projected
`sort_of` reduces its input to the sort at the returned level in every
compatible context. Its second conclusion extends the sequence of
completed calls to the exit heap. The caller can use that sequence
for a later read. [ZapRead](meta/invert-zap-read.goal) also works
before the next call. For a seen handle with a bounded, nonzero
offset-five field, it recovers a completed producer with the same
input and output handles. The producer has its own entry and exit
heaps and budgets. Its reduction holds for the trees at those heaps,
and both trees agree with the current readings.

The proof distinguishes two histories. [ZapPath](meta/invert-zap-path.proof)
contains completed, marked calls and intervening edits that cannot
publish nonzero head results. Each call starts at the preceding heap.
Budgets are local to each call. [ZanLog](meta/invert-zan-history.proof)
records individual edits and the calls that published results, including
recursive calls. [ZapHistory](meta/invert-zap-path.goal) constructs
the second history from the first using the following argument.

1. [ZaoCases](meta/invert-zao-cases.goal) checks the depth, budget and
   loose-variable guards, the memo probe and the field loads on a miss.
   The command covers a hit, a direct return for tags other than LET
   and APP, a LET, or an APP whose function reduces to a lambda.
   [ZaoInduct](meta/invert-zao-induct.proof) uses the intersection of
   the call tree and the postcondition. Each child supplies both the
   actual projected call and the induction hypothesis.
2. [ZaoWarm](meta/invert-zao-warm.proof) reads a producer from the
   incoming log and transports its contextual reduction across the two
   syntax equalities. The hit leaves the log unchanged. A direct miss
   uses reflexivity and stores the original handle.
3. [ZaoBinding](meta/invert-zao-binding.proof) opens the second field
   with the first. [ZaoApplication](meta/invert-zao-application.proof)
   first evaluates the function. It reads the lambda body from the
   returned heap, opens it with the argument and passes the updated
   history to the next recursive call. Both branches use
   [ZaoResume](meta/invert-zao-resume.proof) to carry the log through
   opening and recover the child's history.
4. [ZaoPublish](meta/invert-zao-publish.proof) takes the final pointer
   and size from the heap returned by the child. It relates the
   caller's entry to the heap just before the store, then transports
   the result across that store. The new entry records the exact
   completed call and its proved reduction. The proof uses
   [ZaoEdit](meta/invert-zao-edit.proof) for the physical write and
   [ZaoRecord](meta/invert-zao-record.proof) for the history extension.
5. [ZaoFrame](meta/invert-zao-frame.goal) derives the read and write
   contracts and the cache invariant from the boot and arena hypotheses.
   [ZaoSound](meta/invert-zao-sound.goal) handles a start after quiet
   edits. [ZapSort](meta/invert-zap-sort.proof) permits earlier calls.
   Both use the observed SORT tag and payload at the returned handle.

**Remaining assumptions.** The path is a finite sequence of projected
operations. Deriving it from actual parsing and synthesis remains open.
[ZaoData](meta/invert-zao-run.proof) requires marks for the recursive
calls, syntax shapes, the opening traversal and quiet edits at the
corresponding heaps. The argument evidence covers sorts and locals.
The physical layout, write preservation, stable interpretation,
boot, atom decoding and entry mark remain premises. The result gives
a matching producer without asserting uniqueness or recency.
The next result supplies this path for the covered synthesis branches.

### Head history during recursive synthesis

[ZaqRecursive](meta/invert-zaq-recursive.goal) considers a parsed heap
`S`, a projected synthesis call on `root` and its returned handle `w`
in heap `E`. The syntax trees quoted at these two points are `x0` and
`t0`. Under the stated premises the result gives inference, typing
under the independent rules and membership of the denotation of `x0`
in that of `t0` in the empty environment. The last two claims are
expanded in the required conclusion. The proof uses the same
`VTheory`, hierarchy and interpretation of constants as
[ZalSound](meta/invert-zal-sound.goal).

The two caches interact. A recursive call to synthesize a domain can
write a head pointer that a later `sort_of` reads. Assuming an empty
cache at each read would discard this case. The proof builds the
[sequence of prior calls](meta/invert-zap-path.proof) during synthesis.

1. [ZaqParse](meta/invert-zaq-parse.proof) transports any readable
   head pointer in the parsed heap back through the projected insertions.
   New rows have blank head fields. [ZaqStart](meta/invert-zaq-start.proof)
   excludes such a pointer at boot, so [ZaqIndex](meta/invert-zaq-index.proof)
   can start an empty log at `S`. [ZaqRoot](meta/invert-zaq-root.proof)
   starts the synthesis induction there.
2. [ZaqStep](meta/invert-zaq-step.proof) proves preservation of the
   path by depth induction. A type-cache hit leaves the heap unchanged.
   On a miss [ZaqTravel and ZaqCombine](meta/invert-zaq-combine.proof)
   obtain the path at each child's exit before using the typing
   induction hypothesis. [ZaqPromote](meta/invert-zaq-promote.proof)
   supplies the child's entry path and natural depth.
3. [ZaqReads](meta/invert-zaq-reads.proof) uses the path and the
   [local facts at the read](meta/invert-zaq-site.proof) to prove
   both a contextual sort judgment and the extended path. In
   [ZaqEnter](meta/invert-zaq-enter.proof) this starts at the heap
   returned by synthesis of the domain. Allocation of the fresh
   local and opening the body preserve the head history by the
   assumed quiet edits. The body starts with that history.
4. [ZaqBinder](meta/invert-zaq-binder.proof) repeats the read after
   body synthesis for a PI. [ZaqLambda](meta/invert-zaq-lambda.proof)
   carries the path through closing and PI construction for a LAM.
   [ZaqStore](meta/invert-zaq-store.proof) shows that saving a type
   at offset six preserves the history for offset five. This also
   covers [SORT](meta/invert-zaq-raise.proof) and
   [LOCAL](meta/invert-zaq-local.proof).
5. [ZaqDispatch](meta/invert-zaq-dispatch.proof) uses the same
   local-domain table from the final heap for both binder cases.
   The [top-level proof](meta/invert-zaq-recursive.proof) fixes the
   recursive head and opening operations and applies `ZalSound`.
   It requires neither a path at each sort read nor a contextual
   reduction trace for each inferred type.

**Remaining assumptions.** The parser trace `FxOnly`, both
`ZacReach` histories, the declaration guard and the projected call
are premises. [ZaqData](meta/invert-zaq-dispatch.proof) still requires
branch-specific field and syntax facts, marks, level codes and edits
that leave head pointers alone. At each sort read the proof needs
a safe heap, a visible input, a marked call and decoding of SORT
atoms in the returned heap. [ZaoData](meta/invert-zao-run.proof)
requires the corresponding facts for recursive head calls and
opening. The heap layout, address separation, stable decoding,
quotations and universe assumptions are explicit. These implications
do not yet derive the premises from successful execution on either
input format or joint replay. Other synthesis and head branches,
general beta arguments and comparison remain open.

### Constructor edits on the physical heap

[ZarRecursive](meta/invert-zar-recursive.goal) gives inference,
typing under the independent rules, and membership in the model for
the same projected synthesis branches as `ZaqRecursive`. The
[proof](meta/invert-zar-recursive.proof) uses the physical reachability
predicate `lo` for both caches. It removes the choice of a separate
head heap predicate and the additional inclusion, stability, frame
and write premises for that predicate.

A node lookup may leave the array unchanged. A miss may allocate
a larger buffer and move all the old rows. In both cases the proof
needs the fields at the *returned* addresses. It proceeds as follows.

1. [ZarFrame](meta/invert-zar-frame.proof) identifies the allocation
   descriptor by scanning the bucket heads. It transfers the array
   range from the matching logical buffer through the copy of the
   initialized cells. [ZarApart](meta/invert-zar-apart.proof) transfers
   separation from the counter and buckets. The descriptor stays
   fixed on a bounded store, so `ZkRooms` supplies the physical
   head-store rule. [ZarSlot](meta/invert-zar-slot.proof) transfers
   preservation of the decoded view on a checked increment.
2. [ZarGuard](meta/invert-zar-guard.proof) proves `McEdit` with
   `McNone` on a guarded constructor call. A hit uses reflexivity.
   On insertion the proof uses the two zero fields and the decoding
   of a zero flag. [ZarPermit](meta/invert-zar-permit.proof) supplies
   the bucket tables and calls. [ZarLift](meta/invert-zar-lift.proof)
   transports the result through the simulation at both endpoints.
   This is a claim about the decoded caches. Physical writes to the
   array and the bucket head are allowed.
3. [ZarTrail](meta/invert-zar-trail.proof) composes these edits.
   A [single history](meta/invert-zar-move.proof) gives the preparation
   condition for the type cache and the quiet edits required for the
   head cache. [ZarFresh](meta/invert-zar-fresh.proof) includes the
   increment and the actual reload of the serial number.
   [ZarWalk](meta/invert-zar-tags.proof) applies the constructor law
   to every tag. [ZarReplace, ZarOpen and ZarClose](meta/invert-zar-travel.proof)
   cover replacement, guarded opening and closing followed by PI
   construction. [ZarHead](meta/invert-zar-head.proof) uses the actual
   replacement calls in LET and beta reduction.
4. [ZarReads](meta/invert-zar-reads.proof) pairs the sort judgment
   with a path and a proof that its final heap is reachable.
   [ZarSafe](meta/invert-zar-safe.proof) derives this last fact from
   the publication log. [ZarBinder](meta/invert-zar-binder.proof)
   and [ZarLambda](meta/invert-zar-lambda.proof) recover the guard at
   the opened body and at the final constructor. The PI case follows
   the selected SORT branch. The lambda case uses the closing
   traversal. [ZarDispatch](meta/invert-zar-dispatch.proof) also
   handles the successor allocation for SORT. The guarded
   [type save](meta/invert-zar-save.proof) completes the path.

**What remains conditional.** The hypotheses still include the
logical heap frame, separation and counter law, locality, the
allocation schedule and boot, both endpoint histories, the parser
trace, offset-four guard and quotations. [ZarFields](meta/invert-zar-dispatch.proof)
still requires the branch data, including the type-cache preparation
spanning each domain sort read and fresh call, and the preparation
spanning the PI body sort read and allocation. [ZarData](meta/invert-zar-head.proof)
requires the syntax, opening and marked child facts for the covered
head reductions. Deriving all these facts from one successful execution
on the original bytes remains open for each profile and joint replay.

### Type cache preservation during sort reads

[ZasRecursive](meta/invert-zas-recursive.goal) proves the same
inference, typing and membership conclusion using
[ZasFields](meta/invert-zas-dispatch.proof). The domain sort read
followed by fresh allocation and the PI body sort read followed by
SORT allocation no longer take `ZakPrep` as a premise. This means
that neither interval can install a new nonzero type answer. A
preparation history may still clear a slot.

[ZasReach](meta/invert-zas-reach.proof) uses the physical history
to show that a readable head pointer targets a live row. This includes
the bounded raw type store and the counter reload. It makes no claim
about the type of the target. [ZasRun](meta/invert-zas-run.proof)
uses this fact at a hit. On a miss, a [bounded head write](meta/invert-zas-write.proof)
updates offset five and preserves preparation for offset six. The
[LET](meta/invert-zas-binding.proof) and [beta](meta/invert-zas-application.proof)
cases compose the recursive calls with the actual opening. A prefix
carries the caller's row to the final write.

[ZasSort](meta/invert-zas-sort.proof) applies this result to the
returned head handle. [ZasDomain](meta/invert-zas-domain.proof)
joins it with the [counter and constructor](meta/invert-zas-fresh.proof).
[ZasBinder](meta/invert-zas-binder.proof) follows the selected SORT
constructor after the body read. The proof still requires marked
calls, the decoded sort sites and branch syntax, both endpoint
histories, the other heap and parser premises of `ZarRecursive`,
and the root quotations. It covers the same projected branches.

### Syntax of returned rows

[ZatRecursive](meta/invert-zat-recursive.goal) derives the row
premises for the value stored by the SORT, PI and LAM branches.
[ZatGuard](meta/invert-zat-guard.proof) obtains the matching key in
two ways. On a hit it follows the bucket links to the matching handle.
On insertion it reads the row at the allocated address. In both cases
the key supplied to the guarded call is syntax, so the returned row is
live and its key is syntax. [ZatPermit](meta/invert-zat-permit.proof)
constructs the table and operation evidence on the logical heap.
[ZatLift](meta/invert-zat-lift.proof) transports the result to the
physical heap using the exit pairing.

* [ZatRaise](meta/invert-zat-raise.proof) also derives the exit guard
  and type-cache preparation for the successor SORT.
* [ZatBinder](meta/invert-zat-binder.proof) uses both decoded sort
  sites for the two child guards and follows the selected SORT call.
* [ZatLambda](meta/invert-zat-lambda.proof) uses the domain site and
  inverts closing to obtain the PI call that returned the type.

The [branch facts](meta/invert-zat-dispatch.proof) still require
visibility of the original binder at the save. The returned row and
the binder are different proof obligations. The LAM case still
requires the body exit guard. The site guards, syntax and traversal
data, histories, layout and root quotations still have to follow
from production execution. The independent checker verifies the
conditional implication under the stated model assumptions.

### Binder visibility through recursive calls

[ZauRecursive](meta/invert-zau-recursive.goal) derives the visibility
of the original PI or LAM row when synthesis saves its result.
The input and output judgments are those of `ZatRecursive`. Compare
the data used for [PI](meta/invert-zau-product.proof) and
[LAM](meta/invert-zau-lambda.proof) with their previous versions.
Both omit `KzSeen view H root`. In particular, this proof needs
the original row to be live at entry only.

[ZauGrow](meta/invert-zau-grow.proof) proves `McPrefix` by induction
on the remaining depth allowed by the synthesis guard. A prefix
keeps every live input row live with the same key. It allows array
relocation and updates to memo fields. A cache hit preserves the
heap. On a miss the charge gives the branch budget. The induction
hypothesis is available for calls at the successor depth.
[ZauStep](meta/invert-zau-step.proof) follows the branch with this
budget. For SORT and LOCAL it uses the [successful store](meta/invert-zau-leaves.proof).
For PI and LAM it carries the prefix through the domain call, sort
read, fresh allocation, opening and body call. The final sort
selection or closing traversal extends it to the heap before the
write. [ZauFinish](meta/invert-zau-body.proof) then obtains the
binder's key and extends the prefix through the write.

[ZauDispatch](meta/invert-zau-dispatch.proof) supplies the facts
for the earlier typing argument. It pairs the entry depth proof
with the original mark and derives natural depths for the children.
The heap induction uses neither the typing conclusion nor a premise
asserting that a stored type is correct. The remaining inputs include
the LAM body exit guard, operand visibility, the marked branch and
opening data, sort decoding, layout, boot and parser facts, endpoint
histories and root quotations. The conclusion remains conditional on
the foundational and model assumptions in the goal.

### Operand visibility and the lambda exit guard

[ZavRecursive](meta/invert-zav-recursive.goal) keeps the inference,
declarative typing and membership judgments of `ZauRecursive`.
The new [branch data](meta/invert-zav-step.proof) omit the LOCAL
callback altogether. Compare [PI](meta/invert-zav-product.proof)
and [LAM](meta/invert-zav-lambda.proof) with their predecessors.
Neither supplies `KzSeen view S x` or `KzSeen view N z`. LAM also
omits `lo F`, the guard on the heap after body synthesis.

**Reading a binder.** A successful [cache miss](meta/invert-zav-bounds.proof)
gives bounds for the tag and two operands on the same heap. The
logical layout belongs to a witness heap `G` with `hi G`. A physical
heap `S` satisfying `lo S` need not itself satisfy `hi S`.
[ZavFetch](meta/invert-zav-fetch.proof) uses `ZyMemory` to compare
the three initialized cells. The view agreement moves the parent
to `G`. The copied tag and [binary layout](meta/invert-zav-kids.proof)
give both children there. The proof moves their liveness and syntax
back to `S` and uses the copied fields to identify the actual
operands. A case split on the APP tag selects the shift required
by the layout without a new assumption about tag separation.

**Opening the body.** [ZavBody](meta/invert-zav-body.proof) applies
the successor-depth hypothesis to the domain call. Its heap prefix
and the sort and fresh steps keep the body visible. The fresh node
call supplies the local handle. [ZavOpen](meta/invert-zav-open.proof)
then follows the opening traversal. A matching bound variable returns
the local. On a binary step, the proof transports the second child
and the local through the first call, and follows the second call
from that heap. Reuse preserves the original row. Reconstruction
uses the constructor's returned row. Thus the opened body is visible
before the induction hypothesis is used on its synthesis.

**Closing the inferred type.** The final PI call in the lambda tail
supplies its exit guard. [ZavBack and ZavExit](meta/invert-zav-exit.proof)
transport it backward through the constructor history. An empty
path keeps the heap unchanged. Every actual edit has an entry guard,
which suffices for the preceding path.

**Reading a LOCAL.** [ZavRight](meta/invert-zav-local.proof) uses
the represented row, the LOCAL key shape and arena closure to prove
that the second field is live. The sentinel is live too.
[ZavAll](meta/invert-zav-all.proof) derives the disjunction of zero
or syntax from the logical history. `ZavClassify` transfers it to the
physical heap. `ZavLocal` uses the nonzero check on the successful
type store to exclude the sentinel.

The proof still needs the logical layout, frame, boot and allocation
facts. The branch data still supply child marks, sort sites, level
codes and syntax. The remaining premises include the parser trace,
both endpoint histories, head and opening data, input and output
quotations and the foundational and model assumptions.

### Deriving the sort inputs from synthesis

[ZawRecursive](meta/invert-zaw-recursive.goal) replaces `ZaqSite`
with [ZawSite](meta/invert-zaw-dispatch.proof). On a PI or LAM miss
the old site supplied the guard on the heap after domain synthesis
and visibility of the domain type there. PI also needed these facts
after body synthesis. Both now follow from the calls themselves.
The new site still supplies a mark on each depth-zero head call
and the atom decoding law on its exit heap.

[ZawPhysical](meta/invert-zaw-physical.goal) states a separate heap
theorem. At every natural depth, a successful projected synthesis
on a visible root in a guarded heap returns a visible handle in
a guarded heap and preserves the original rows under `McPrefix`.
The statement expands this conclusion. It assumes the represented
arena, scan and word laws, initialization, descriptor separation,
counter behavior, key shape and logical layout. It uses no call marks,
endpoint histories, typing judgments or semantic model. In particular
`lo E` here is the guard `ZkReach`. It does not imply that every LOCAL
was made by a complete fresh call, as required by `ZacReach`.

**Cache hits.** [ZawReach](meta/invert-zaw-reach.proof) establishes
[liveness of type pointers](meta/invert-zaw-live.proof) by induction
on guarded changes. [ZawObserve](meta/invert-zaw-hit.proof) combines
the read at offset six with liveness and the nonzero test to exclude
the sentinel. This proves visibility. Establishing the type judgment
of the cached entry still uses the earlier cache argument.

**Sort calls.** [ZawHeadRun](meta/invert-zaw-head.proof) handles
the projected head reductions by induction, including LET and
the supported APP beta route. The two [operand reads](meta/invert-zaw-operands.proof)
come from the represented row. After a replacement the proof uses
the returned handle to resume reduction. [ZawReadSort](meta/invert-zaw-read.proof)
projects the depth-zero call and composes its heap prefix with the
one from synthesis. This step requires no level interpretation.

**Synthesis misses.** [ZawRun](meta/invert-zaw-run.proof) separates
the cache hit from the four projected miss cases. The [SORT and
LOCAL leaves](meta/invert-zaw-leaves.proof) and both [binder
tails](meta/invert-zaw-tails.proof) use [ZawSave](meta/invert-zaw-save.proof)
to identify the returned value with the stored handle and carry its
visibility across the write. [ZawAlong](meta/invert-zaw-body.proof)
uses the induction hypothesis first on the domain. The sort, fresh
and opening operations carry the body into the next heap. The same
hypothesis then applies to the opened body at the successor depth.
[PI](meta/invert-zaw-product.proof) and [LAM](meta/invert-zaw-lambda.proof)
combine the derived guards and visible operands with the remaining
site facts. [ZawDispatch](meta/invert-zaw-dispatch.proof) supplies
the earlier theorem with both reconstructed sites.

The recursive typing result retains the original parser, history,
mark, syntax, level, quotation and foundational premises. Its call
relation covers SORT, LOCAL, PI and LAM misses and the projected
cache hits. A production success has yet to supply that relation
and its premises for every accepted route.

### Deriving the replacement guards

[ZaxRecursive](meta/invert-zax-recursive.goal) replaces `ZarData` by
[ZaxData](meta/invert-zax-head.proof) and preserves the other premises
and all three conclusions of `ZawRecursive`. The LET and APP callbacks
no longer supply the heap guard and visible result of replacement.
The APP callback also drops visibility of the function operand.

[ZaxPhysical](meta/invert-zax-physical.goal) exposes a stronger result
of the head induction. It gives the visibility of the returned syntax
as well as the guard and preservation facts. [ZaxDepth](meta/invert-zax-depth.proof)
uses the charge witness already supplied at a cold head call. The depth
is at most the natural head limit. Induction along that inequality and
predecessor closure give a natural depth and hence a natural successor
for the recursive function call.

For [LET](meta/invert-zax-let.proof), the original guarded row gives
both operands. The opening induction gives a path and a visible result.
Transporting the initial guard along the path gives the replacement
exit guard. For [beta](meta/invert-zax-beta.proof), the recursive head
call first produces a lambda. Read its body in the returned heap and
transport the original argument there along the preserved prefix.
Opening now has two visible operands in the same heap.
[ZaxHead](meta/invert-zax-head.proof) supplies these facts to the earlier
head theorem. The APP case uses the function operand before applying
the recursive head guarantee to its call.

The tag interpretations, syntactic decomposition, argument and opening
judgments and recursive marks remain explicit. Visibility by itself
cannot establish the quotation of an opened term or the type of the
argument. The guarded node relation also still requires well-formed
inputs and row ordering.

### Deriving the exit history

[ZayRecursive](meta/invert-zay-recursive.goal) keeps the three
conclusions of `ZaxRecursive` and removes one input, the `ZacReach`
history of the exit heap. [ZayHistory](meta/invert-zay-history.goal)
spells out the stronger intermediate conclusion. Every heap predicate
that holds at initialization and is closed under guarded memo writes,
non-LOCAL nodes and complete fresh calls holds at the returned heap.
The proof requires the entry history, a successful projected call,
the quotation map and the logical layout. It uses no call marks,
root `BqQuote` judgments or interpretation of the constants.
It does not identify a unique execution trace.

**Distinguishing the tags.** A word bound for decoding the tags
must be proved. [ZayNonzero and ZayRoom](meta/invert-zay-range.proof)
use parser preservation of the initialized sentinel. Its blank key
cannot represent the visible root. The row containing the root
therefore follows the sentinel. With eight words per row this provides
a range covering tag eleven. [ZaySeparate](meta/invert-zay-tags.proof)
uses that range to distinguish LOCAL from SORT, BOUND and each
binary tag. This rules out introducing a LOCAL as an ordinary node
during opening, closing or construction of the returned type.

**Writes and head calls.** [ZayLength](meta/invert-zay-length.proof)
transfers the vector length from the paired descriptor and bounds it
by the capacity, allocation limit and word maximum.
[ZayWrite](meta/invert-zay-write.proof) uses this bound and the
offset-five read to construct an allowed head store. The closure
property quantifies over heaps. Its store witness uses equal zero
budgets on the two sides of the write, which leaves the budget
unchanged. The enclosing call retains its own budgets.
[ZayHead](meta/invert-zay-head.proof) follows the guarded head
reduction. The replacement steps use the induction on opening.
The recursive function call, replacement and resumed head call
each preserve the predicate before the final cache write.

**Synthesis.** [ZayRun](meta/invert-zay-run.proof) proves preservation
by induction on the remaining depth. A [cache hit](meta/invert-zay-leaves.proof)
returns the input heap. On a miss the proof handles SORT and LOCAL
directly. For [both binders](meta/invert-zay-body.proof) it applies
the induction hypothesis first to domain synthesis and then to
the opened body. Between them the sort read preserves the predicate,
the entire fresh operation gives one history step, and opening
uses only non-LOCAL nodes. [The PI and LAM tails](meta/invert-zay-tails.proof)
follow the selected sort constructor or the closing traversal and
product constructor respectively. The [type store](meta/invert-zay-common.proof)
uses the preserved root and the visible value before the write.

**Remaining input history.** `FxOnly` follows the abstract arena and
bucket array through parser insertions. Its step supplies an older
key and a row and bucket update. It does not record a guarded physical
node call for every insertion or rule out an arbitrary LOCAL tag by
itself. A parse tree can supply more information than this log.

### Deriving the entry history from constructor calls

[ZazRecursive](meta/invert-zaz-recursive.goal) proves the same
`MrInf`, declarative typing and semantic membership conclusions as
`ZayRecursive`. It derives four of the earlier premises together.

| Fact at the input to synthesis | Where it comes from |
| --- | --- |
| `ZacReach` from initialization | Every constructor in the parse tree has a non-LOCAL tag and meets the physical call guard. |
| A live syntax row for the root | The hit or insertion returns a row carrying the requested key. |
| `FxOnly` from the same initial heap | Observing the same constructors gives the insertion and bucket history. |
| Zero in field four of the root | The counter remains zero, bounds all local identifiers and agrees with the free-variable representation. |

[ZazParse](meta/invert-zaz-tree.proof) projects the calls made by
`kernel.mkt::atom` and `parse` onto the arena and its budget. Its
two rules use the physical constructor directly. The
[atom rule](meta/invert-zaz-build.goal) allows SORT, BOUND, NAT,
LIT, SUCC, REC and PRIM, with a scalar first field and zero second
field. The binary rule parses the left child, then the right child,
then calls PI, LAM, APP or LET with the resulting handles. The
output heap and remaining budget of each call feed the next one.
The parse finishes at the exact heap, budget and root used by synthesis.
The projection forgets tokens, name resolution and scalar validation.
It covers trees built by these constructors, excluding global lookups.

The proof assumes [ZazKeys](meta/invert-zaz-guards.proof), the
syntax and dependency projections for each class of keys, and at least
13 buckets. The production constant is 2,097,169. [ZazWidth](meta/invert-zaz-width.goal)
uses the initialized bucket length and capacity to bound the largest tag.
[ZazLeaf and ZazFork](meta/invert-zaz-tags.goal) separate the tags
by decoding their words. [ZazRun](meta/invert-zaz-tree.goal) carries
the left child's liveness through the right parse using the preserved
heap prefix. The two live children and the sentinel supply every
dependency of the parent. A guard on the result of the parse would
be insufficient to recover those intermediate guards.

**Bucket history.** [ZazObserved](meta/invert-zaz-observed.goal)
finds the actual in-range bucket and search or insertion for each
guarded logical node. [ZazLift](meta/invert-zaz-lift.goal) transports
a log through the paired heaps using equality of the views and
pointwise agreement on live bucket cells. Before any insertion the
log can end at the original table. A hit in this case would need
a [nonzero head](meta/invert-zaz-copy.goal) in a
[zero bucket](meta/invert-zaz-empty.goal). After an insertion the
log can end at any table agreeing on the live interval.
[ZazAppend](meta/invert-zaz-step.goal) transfers the collision link,
the store and all other bounded cells. This argument needs no
equality between the table functions outside that interval.

**Free variables.** [ZazSlot](meta/invert-zaz-slot.goal) proves
that a physical constructor preserves the fresh counter.
[ZazEntry](meta/invert-zaz-entry.goal) puts the zero counter together
with both histories and the visible root. [ZazGate](meta/invert-zaz-gate.goal)
uses the resulting local trace and the paired heap to bound every
occurring identifier. [ZazClear](meta/invert-zaz-clear.goal) uses
the row representation to prove the zero read, which is transported
back to the physical allocation. This use of the zero counter is
specific to a tree starting immediately after initialization.

### Primitive sequences and the next parse

The production entry point runs eleven calls to `telescope` before
ordinary declarations. Each one can change the memo columns and
advance the fresh counter. [ZbaTraverse](meta/invert-zba-traverse.goal)
works from an existing allocation history with no counter reset.
[ZbaTelescopeStep](meta/invert-zba-telescope.goal) follows a parse,
synthesis at depth zero and `sort_of`. It preserves the handle of
the parsed type through both later calls. This is the handle that
`telescope` appends to `a.rules`.

[ZbaSequenceRun](meta/invert-zba-sequence.goal) proves by induction
that all earlier handles stay visible, including after reallocation.
At length `j`, the next parsed type is recorded at `rules j`.
[ZbaStartup](meta/invert-zba-startup.goal) supplies the step proof
for the physical projection and allows a further parse at the final
heap and budget. [ZbaFirst](meta/invert-zba-first.goal) derives the
history, heap guard, local trace at the resulting counter and root
visibility for that next parse. For any positive PRIM payload at most
the sequence length, [ZbaLookup](meta/invert-zba-lookup.goal)
supplies the in-range predecessor index and visibility of its rule.
The length is natural by [ZbaCount](meta/invert-zba-count.goal).

The sequence can have any length. Its synthesis projection covers
SORT, LOCAL, PI and LAM misses. The second fixed telescope already
contains `(P x)` and `(Sub A P)`, so it also needs APP and PRIM.

### Synthesis with an installed rule table

[ZbbRun](meta/invert-zbb-run.goal) follows a larger recursive projection.
It keeps a physical allocation and memo history, a guard on the heap
and visibility of the returned handle. Earlier rows remain visible.
The induction starts with a table of visible handles for indices
below the current length. [ZbbTables](meta/invert-zbb-prim.goal)
carries it along a heap prefix. The extra branches work as follows.

* [ZbbPrimitive](meta/invert-zbb-prim.proof) uses the positive
  one-based payload, its bound and the word round trip to identify
  the predecessor. It uses that entry in the common checked store.
* [ZbbApply](meta/invert-zbb-apply.proof) follows the function through
  synthesis and head reduction, reads the PI fields there and checks
  the argument type against the domain. It opens the body with the
  original argument in the heap left by the successful comparison.
* [ZbbLetStep](meta/invert-zbb-let.proof) keeps the effects of checking
  the value, opens the body with that value and saves the result
  of synthesizing the opened body.

[ZbbUnfold](meta/invert-zbb-layer.goal) proves both inclusions for
one unfolding. Nested calls still run the charged guard and cache
probe. [ZbbComparison](meta/invert-zbb-equal.proof) derives the heap
and history facts for the positive `TxEqual` paths with identical
handles or identical head results. It does not cover recursive
structural comparison or the speculative APP loop.

[ZbbSequenceRun](meta/invert-zbb-sequence.goal) supplies a visibility
proof for the first `j` entries to the step checking entry `j`.
The next section proves that synthesis reads only that prefix.
[ZbbFirst](meta/invert-zbb-first.goal) then follows the next parse
and synthesis at depth zero. It derives the local traces at both
counters and visibility of each in-range rule at the final heap.
Its sequence premise uses a single array indexed at successive lengths.

### The eleven registrations and the next synthesis

The rules vector can move on each reserve. [ZbcRead](meta/invert-zbc-base.proof)
uses the predecessor equation from the PRIM store to prove that the
read lies in the live prefix. [ZbcTransfer](meta/invert-zbc-transfer.proof)
lifts agreement on that prefix through the recursive dispatcher.
[ZbcTelescope](meta/invert-zbc-telescope.goal) preserves the exact
parse, synthesis and sort calls when the backing array changes.

[ZbcBuilt](meta/invert-zbc-build.proof) starts with an empty vector
and arbitrary buffer contents. It applies [IlPushed](meta/loader-store.proof)
to each reserve and push. Induction keeps the sequence valid in
every buffer agreeing on the live prefix. The result gives the final
capacity bounds and the single-array sequence used by `ZbbFirst`.
In particular, the proof needs no agreement on spare capacity.

[ZbcEleven](meta/invert-zbc-eleven.proof) threads the arena, remaining
budget, rule buffer and capacity through the eleven literal calls.
The projected `LtSynth`, `LtReserve` and `LtRule` select depth zero,
one additional slot and the parsed type handle.
[ZbcRegistered](meta/invert-zbc-registered.goal) combines the two
inductions. [ZbcFirst](meta/invert-zbc-first.goal) derives the vector
bounds and the heap conclusions after the next parse and synthesis
from this batch instead of assuming the single-array sequence.

**Scope.** This result assumes a successful `ZbcBatch` and a link
from its byte reader to `ZazParse`. The next result supplies that
link for the compact reader with zero globals.

### From reader calls to the allocation trace

[ZbdFirst](meta/invert-zbd-first.goal) replaces the reader parameter,
the link premise and the separate allocation trace for the next
type with the corresponding reader operations. It covers the
eleven literal calls followed by the type of the first declaration.
The theorem takes the starting cursor as a parameter. Connecting it
to the cursor after the name in [declaration](kernel.mkt) remains
open. The type parse may stop before the end of the input. The
result ends after synthesis of the type, before `sort_of`.

* [ZbdNode and ZbdTree](meta/invert-zbd-base.proof) project each
  reader state to a heap and a budget. The two children of a
  constructor meet at one state. The constructor runs on the
  second child's exit state.
* [ZbdTags](meta/invert-zbd-fixed.proof) checks the tags of all
  nineteen fixed spellings. [ZbdLookup](meta/invert-zbd-lookup.proof)
  rules out a global hit because it would require an index less than
  zero. A local hit creates a BOUND node at the returned distance.
  [ZbdReadLeaf](meta/invert-zbd-read.proof) also handles the
  decimal literal path.
* [ZbdApply](meta/invert-zbd-loop.proof) carries a partial application
  from the initial state through every argument and APP allocation.
  [ZbdMore and ZbdNamed](meta/invert-zbd-binders.proof) construct
  the PI, LAM and LET traces. [ZbdRules](meta/invert-zbd-rules.proof)
  proves the six cases needed to apply the reader induction.
* [ZbdClosed](meta/invert-zbd-closed.goal) uses the successful cursor
  and binder checks to give a call ending at the literal length with
  zero active names. [ZbdLink](meta/invert-zbd-link.proof) derives
  the allocation trace for the same endpoints and handle.

**Scope.** The assumptions still include a successful projected
batch, a reader call and synthesis. The cursor and binder checks are
part of the batch projection. The proof has yet to derive those
operations from an execution, connect the observations on reader
states to the decoder, or justify the guards on recursive node calls.
The dispatcher groups tags differently from the source. NAT, LIT,
SUCC, REC and SEALED misses remain open. After startup the counter
can be nonzero and the cache populated. The next result addresses
free locals. Typing still needs a semantic cache invariant across calls.

### Free locals in the first declaration

[ZbeFirst](meta/invert-zbe-first.goal) follows the first declaration
that parses a body, with zero globals. Under the listed premises,
the type has no free local serial after parsing. After synthesis,
`sort_of` and the body parse, the type, body and all eleven rule
handles are visible in the same heap. Their represented syntax
contains no free local, and each physical field at offset four reads
zero. These are the two field values tested by
[declaration](kernel.mkt) before it calls `check`.

The distinction matters after startup. A bound on serial numbers
by the current fresh counter allows older locals. The
[syntax predicate](meta/invert-zbe-base.proof) excludes every
serial, even zero. It says nothing about the scope of de Bruijn
indices. The stored field at offset three tracks that separate issue.

1. [ZbeFields](meta/invert-zbe-fields.proof) follows bucket search
   and insertion. It recovers the tag and both operands at the
   returned handle. [ZbeAtom](meta/invert-zbe-leaves.proof) rules out
   LOCAL at each permitted leaf. [ZbeBinary](meta/invert-zbe-binary.proof)
   transfers absence of occurrences from the two operand trees.
2. [ZbeChecked](meta/invert-zbe-checked.proof) combines the cases.
   [ZbeLift](meta/invert-zbe-lift.proof) transports the whole
   constructor implication across the simulated heaps.
   [ZbeParse](meta/invert-zbe-parse.proof) carries the first child
   across the second parse and [both children](meta/invert-zbe-build.proof)
   across the final node call.
3. [ZbeClear](meta/invert-zbe-clear.proof) uses the free-field
   representation law `LzFree` to deduce the stored zero.
   [ZbeGate](meta/invert-zbe-gate.proof) proves the field lies
   within the row and transfers the read to physical memory.
4. [ZbeNext](meta/invert-zbe-next.proof) follows a telescope
   through synthesis and the sort read. [ZbeSequence](meta/invert-zbe-sequence.proof)
   preserves every earlier handle. [ZbeStartup](meta/invert-zbe-startup.proof)
   combines these steps with the history of the growing table.
5. [ZbeBody](meta/invert-zbe-body.proof) starts the body with the
   heap and budget returned by the sort read. [ZbeFinish](meta/invert-zbe-finish.proof)
   transports the type and rules into the body's exit heap. The
   final claim expands both the occurrence test and the field read.

**Scope.** The theorem assumes the projected batch, two successful
reader calls with a shared cursor and name table, synthesis in
`ZbbLayer`, a sort read, and the stated heap and decoding laws.
The fields alone do not imply that the body has the declared type.
The next theorem follows body checking and sealing for a successful
projected case. The execution link and semantic validity of earlier
cache entries remain open.

### Sealing the first theorem

[ZbfFirst](meta/invert-zbf-first.goal) specializes the first
declaration to a theorem. The projected sort read returns level
zero and the body parse finishes with no active names. The theorem
takes successful body synthesis, a positive comparison and a
physical `fresh` call. It proves that the returned handle represents
an atom with no free locals. Its row in the final heap has tag 12,
the successor of the pre-seal counter as its first operand, the
declared type as its second operand and zero as its newest local.
The rule table, type and body still contain no free locals. The
inferred type handle remains visible.

* [ZbfCheck](meta/invert-zbf-check.proof) follows the comparison
  in the heap left by body synthesis. The declared type is the
  first argument, and the inferred type is the second. The positive
  paths in `TxEqual` cover identical handles and identical heads.
* [ZbfPermit](meta/invert-zbf-permit.proof) discharges the
  constructor checks with the visible type, the sentinel and
  `ZbfKey`. This key law treats the serial as a scalar and the type
  as a dependency. [ZbfReplay](meta/invert-zbf-replay.proof) rebuilds
  the checked increment and node call using the actual slot reload.
* [ZbfSealed](meta/invert-zbf-sealed.proof) excludes BOUND, LOCAL
  and the four binary tags. [ZbfLift](meta/invert-zbf-base.proof)
  transfers the resulting atom to the physical view.
  [ZbfColumns](meta/invert-zbf-columns.proof) identifies all three
  fields using in-bounds reads in the coupled heaps.
* [ZbfSeal](meta/invert-zbf-seal.proof) starts from the physical
  call and proves the field values and allocation history.
  [ZbfContext](meta/invert-zbf-context.proof) supplies the heap and
  synthesis facts used by [ZbfEnd](meta/invert-zbf-end.proof).

**Scope.** The allocation proof identifies the type pointer.
Proving that the body inhabits that type still requires semantic
soundness of synthesis and conversion on the same execution.
The following stages connect the projected header, closing delimiter
and name operations. Deriving those projections and the key laws
from production remains open.

### Reading back a sealed theorem

[ZbgFirst](meta/invert-zbg-first.goal) starts with an empty name
vector and a projected `thm` command. It connects the global handle
to the result of `fresh` and the type pointer in the sealing heap.
It also proves what a successful `check` request reads from the name
vector when that theorem is the only global.

* [ZbgCommand](meta/invert-zbg-command.proof) takes the name bounds,
  both parses, closing cursor and installation from the same
  `NeSmallRaw`. [ZbgBalance](meta/invert-zbg-balance.proof) follows
  the parser through nested pushes and pops. [ZbgRegister](meta/invert-zbg-register.proof)
  handles both appending a row and reusing space left by a binder.
  It relates the active prefix to the bytes, handle and theorem flag.
* [ZbgSelect](meta/invert-zbg-select.proof) proves a match at index
  zero for a slice with that spelling. [ZbgReply](meta/invert-zbg-reply.proof)
  proves the converse for a successful request. Lookup precedes the
  type parse. The flag and handle are read from the returned vector.
  [ZbgHold](meta/invert-zbg-hold.proof) proves that all four offsets
  remain in bounds and the corresponding words are unchanged.
* [ZbgTrailActive](meta/invert-zbg-trail.proof) carries the active row
  through any finite sequence of these requests, threading the cursor,
  vector and physical length. [ZbgLater](meta/invert-zbg-later.proof)
  transfers the original handle's certificate to the value read back.

**Scope.** The sequence tracks name operations. Each request can
supply its own arena state. The tag, serial and payload in this
conclusion refer to the sealing heap. The result neither requires
nor establishes successful synthesis or conversion of requested types.

### Parsing a request with one global

[ZbhFirst](meta/invert-zbh-first.goal) specializes to the request
immediately following that theorem. The type parse starts at the
declaration's exit cursor with the installed name vector, the heap
returned by `fresh` and its remaining budget. The request records its
actual type handle and parse exit state. Both this handle and the
global are visible at parse exit. Their quoted trees have no free
locals, and their physical fields at offset four are zero.

* [ZbhLookup](meta/invert-zbh-lookup.proof) separates local references
  from reuse of the sole global. The global branch of
  [ZbhParse](meta/invert-zbh-base.proof) keeps the same heap and budget.
  `ZbhDirect` describes the reader returning the existing word and
  state. It has no premise about their semantic interpretation.
* [ZbhGuardThen and ZbhGuardAdd](meta/invert-zbh-guard.proof)
  carry the global through a balanced parse and a binder push.
  [ZbhRules](meta/invert-zbh-rules.proof) combines all six parser
  branches. [ZbhExpose](meta/invert-zbh-expose.proof) derives both the
  name operation and the allocation trace from one projected request.
* [ZbhClosed](meta/invert-zbh-closed.proof) preserves the visible
  global across both children of a binary constructor.
  [ZbhPhysical](meta/invert-zbh-physical.proof) derives the heap
  premises from the startup laws and reads the two free-variable
  fields from the parser's output heap.

**Scope.** Closure here means absence of free locals. It does not give
a typing judgment. The runtime reads the sealed tag after synthesis
and the sort probe, and checks the two free-variable fields later
still. This proof ends at parse exit.

### Checking the next request

[ZbiFirst](meta/invert-zbi-first.goal) takes the same initial
theorem and request, then follows the projected operations in
[declaration](kernel.mkt). It assumes successful synthesis of the
requested type, a sort probe returning level zero, a successful
sealed-tag test, synthesis of the selected handle and a positive
comparison. The two reads at offset four are proved zero in the
heap **after** the sort probe. The payload in that heap is the
type given in the original theorem declaration.

* [ZbiStart](meta/invert-zbi-start.proof) keeps the declared type
  visible and all eleven rule entries closed in the sealing heap.
  [ZbiTraverse](meta/invert-zbi-traverse.proof) carries the heap
  history through the request, including references to the global.
* [ZbiRight and ZbiPayload](meta/invert-zbi-payload.proof) use the
  compact row representation twice. The key of the live handle
  persists across the heap prefix. Its right operand identifies
  the type payload in each heap using the corresponding sealed tag.
  The position of the underlying vector can change.
* [ZbiContext](meta/invert-zbi-context.proof) supplies the heap
  facts for [ZbiProbe](meta/invert-zbi-probe.proof).
  [ZbiEnd](meta/invert-zbi-end.proof) establishes the premise for
  the selected value by transporting the visibility of its declared
  type and instantiating [ZbiLeaf](meta/invert-zbi-leaf.proof).
  This last call uses the charged guard and the shared LOCAL or
  SEALED branch at depth zero.
* [ZbiAnswer](meta/invert-zbi-answer.proof) distinguishes the
  results by reading offset six in the heap after the sort probe.
  With an empty cache the returned type is the original declared type.
  With a populated cache the returned type is the word in that cell.
  The final comparison uses the requested type first and this result
  second. Both checked handles and the eleven rules remain visible
  and free of locals in the final heap.

**Scope.** The cache-hit result identifies a word. Its semantic
validity needs a proof about previous writes. The selected handle has
a specialized synthesis proof. The requested type and earlier declaration
still use the restricted `ZbbLayer`, which omits general SEALED misses.
Comparison covers identical handles or identical heads. The projection
of those calls, the successful tag test and the heap representation
laws still need to follow from execution. There is no conclusion here
that the original body inhabits its type or that all accepted inputs
are sound.

### The sealed type cache

[ZbjFirst](meta/invert-zbj-first.goal) strengthens the query result.
On both branches of the cache probe, the selected global synthesizes
the handle of the declared type. The positive comparison uses the
requested type first and that declared type second, with the original
heaps and budgets. The statement adds two premises to `ZbiFirst`.
Equal keys for a SEALED row must agree on its tag, and a guarded
history must reach the heap after the sort probe.

* [ZbjCache](meta/invert-zbj-cache.proof) requires each nonzero
  type pointer on a sealed row to equal the row's payload.
  [ZbjOrigin](meta/invert-zbj-origin.proof) proves this at startup.
  [ZbjMatchRow](meta/invert-zbj-key.proof) uses the tag law
  `ZbjTags` and the sealed layout law `ZbfKey`.
* [ZbjTrail](meta/invert-zbj-trail.proof) distinguishes allocation,
  head writes, type stores on other tags, and execution of the
  shared LOCAL or SEALED branch. [ZbjSave](meta/invert-zbj-save.proof)
  transports the row back through the prefix from nested calls.
  [ZbjLeaf](meta/invert-zbj-leaf.proof) checks the actual store on
  a miss. [ZbjCarry](meta/invert-zbj-carry.proof) proves the cache
  invariant by induction over the history.
* [ZbjFinish](meta/invert-zbj-finish.proof) uses [the physical
  read](meta/invert-zbj-hit.proof) at column six and the payload at
  column two. [ZbjCompare](meta/invert-zbj-compare.proof) preserves
  the history through the restricted comparison. The final heap
  again satisfies the invariant.

The history here is a premise about the earlier writes. Visibility
alone allows arbitrary live handles in column six. Equality of the
cached and declared handles leaves both typing of the original
declaration and semantic validity of its type to be proved.

### Deriving the write history

[ZbkFirst](meta/invert-zbk-first.goal) discharges the history
premise of `ZbjFirst` and proves the SEALED tag at the heap where
the query synthesizes the selected value. The synthesis premise
now starts with the guard, the cache probe and the first two
dispatch tests in [synth](kernel.mkt). The conclusion includes
the tag, the declared type handle, the comparison against that
type and the preserved cache invariant.

1. [ZbkTail](meta/invert-zbk-base.proof) records which term and
   input heap justify a write. The later store can happen after
   a sequence of nested calls. [ZbkSeparate](meta/invert-zbk-tags.proof)
   uses word decoding to distinguish each of SORT, LOCAL, PI, LAM,
   PRIM, APP and LET from SEALED. [ZbkRun](meta/invert-zbk-run.proof)
   uses this fact at each recursive miss of the restricted dispatcher.
2. [ZbkStartup](meta/invert-zbk-startup.proof) instantiates this
   argument for the eleven registrations.
   [ZbkDeclare](meta/invert-zbk-declare.proof) follows the theorem's
   type and body through synthesis and comparison.
   [ZbkSeal](meta/invert-zbk-seal.proof) includes the counter update,
   reload and node operation.
3. [ZbkTrace](meta/invert-zbk-trace.proof) obtains the history through
   the sort probe and preserves the earlier rows.
   [ZbkTag](meta/invert-zbk-tag.proof) identifies the sealed row in
   the new heap using the stored record and the key representation.
4. [ZbkGuard](meta/invert-zbk-guard.proof) preserves the budget
   debit, memo hit and operand reads. At the actual tag,
   [ZbkBranch](meta/invert-zbk-dispatch.proof) rules out SORT
   and proves the shared LOCAL or SEALED branch. Any continuation
   after these tests is unreachable on this miss.

**Scope.** The theorem still takes the successful projected operations
and representation laws, including `ZbjTags`, as premises. The earlier
recursive dispatcher covers the seven listed cases and memo hits.
The selected global has a separate proof through the two leading
tests. General recursive misses on globals, other synthesis arms,
comparison beyond equal handles or equal heads, and the connection
from the program's acceptance to these operations remain open.
The handle result alone gives no typing judgment for the original
body.

### Recursive references in a query

A type such as `(let saved identity (Pi Q Prop (-> Q Q)))` refers
to `identity` even though the binder does not occur in the body.
Checking the type can synthesize the sealed global and populate its
type cache before the query asks for the global's type again.

[ZblFirst](meta/invert-zbl-first.goal) uses one recursive dispatcher
for both synthesis calls in the query. It obtains the SEALED tag
and the comparison of the requested type with the original declared
type. The final heap again satisfies the sealed cache invariant.

* [ZblLayer](meta/invert-zbl-layer.proof) adds the leading SORT
  and LOCAL or SEALED tests to each recursive miss. The remaining
  path uses the earlier seven-case layer with this same recursive
  dispatcher. [ZblSkip](meta/invert-zbl-skip.proof) embeds each
  non-SEALED path into the earlier layer.
* [ZblNested](meta/invert-zbl-answer.proof) proves at every natural
  depth that a successful call on a visible sealed row returns its
  payload under the cache invariant. [ZblSeen](meta/invert-zbl-seen.proof)
  preserves the history and result visibility. [ZblRun](meta/invert-zbl-run.proof)
  combines this case with the other branches by depth induction.
* [ZblTrace](meta/invert-zbl-trace.proof) uses the earlier dispatcher
  for rule registration and the first declaration. It carries the
  extended history through the query and sort probe.
  [ZblRecord](meta/invert-zbl-record.proof) recovers both the tag
  and the payload in the heap supplied to the second synthesis call.

**Scope.** The inputs still describe successful projected operations
and assume the physical representation laws. The query now handles
recursive misses on the one installed global. More globals and
general comparison require further work.

### Natural number synthesis

[ZbmFirst](meta/invert-zbm-first.goal) uses [ZbmLayer](meta/invert-zbm-layer.proof)
in both synthesis calls of the query. A miss tests SORT and the
shared LOCAL or SEALED branch, then PRIM, NAT, LIT, SUCC and REC.
The remaining cases are APP, LET and the two guarded binder paths.
[ZbmRun](meta/invert-zbm-run.proof) uses the same fixed point in
recursive calls. It preserves the heap and sealed cache conditions.
Registration and the first declaration still use the earlier layer.

The [source reader](recursor.mkt) has two outputs. The default
translates the returned expression to `RcSyntax`. The `calls` mode
retains all 20 calls of `rec_type` in source order, including shared
handles. Each of the 19 binds passes the result, heap and remaining
budget to the next call. [ZbmRecBuild](meta/invert-zbm-rec.proof)
proves preservation through that sequence. [ZbmStore](meta/invert-zbm-store.proof)
connects the result to the checked cache write. The source reader,
including its interpretation of numeric tags, remains trusted.

### Decoding the recursor type

[ZbnPhysical](meta/invert-zbn-physical.goal) concerns a successful
projected synthesis call on a reachable REC row with an empty type
cache. Its statement chooses **one decoder for every reachable view**
before quantifying over the synthesis call. The term comes from the
initial heap and the inferred type from the final heap.

1. [ZbnFamily](meta/invert-zbn-family.proof) recovers the logical
   history and derives a decoder with depth bounded by the successor
   of the maximum word index. [ZbnLogical](meta/invert-zbn-logical.proof)
   obtains its premises from the logical arena operations.
   [ZbnDecode](meta/invert-zbn-lift.proof) transfers the decoding
   equations to the paired physical views.
2. [ZbnRows](meta/invert-zbn-hit.proof) derives the key of each
   returned row from its fields. [ZbnKnown](meta/invert-zbn-value.proof)
   states that any decoder satisfying the equations in a later view
   reads the specified term there. This allows shared children to
   survive intervening allocations. [ZbnRec](meta/invert-zbn-rec.proof)
   applies those equations to the source-derived graph and obtains
   the separately written [RcExpected](meta/recursor.proof).
   [ZbnNat, ZbnLit and ZbnSucc](meta/invert-zbn-small.goal) also
   identify the three smaller builders' outputs.
3. [ZbnBranch](meta/invert-zbn-branch.proof) excludes the earlier
   tests. [ZbnMiss](meta/invert-zbn-miss.proof) unfolds the fixed
   point once after the charged cache probe. [ZbnCache](meta/invert-zbn-cache.proof)
   transports the result through the final write. [ZbnMeaning](meta/invert-zbn-stored.proof)
   uses `RcType` under `VTheory` and `VInfinity` to prove membership
   for every environment and the empty-context semantic judgment
   `KIn` at the decoded type.

The theorem assumes the word and arena representation laws, frame
and initialization conditions, the sentinel equations and the
meaning of the relevant leaf, PI and APP keys. It does not assume a
decoder or membership at the result. Deriving the key equations for
each named recursor and the projected run from execution remains
open at this stage. [The named recursor proof](#typing-the-named-recursors)
derives the typing judgment for this branch from the common decoder
laws and the two supported motive levels.

### Rereading a recursor type

[ZboPhysical](meta/invert-zbo-physical.goal) adds two consequences
of a successful projected REC miss. The type memo in the output
heap contains the nonzero handle returned by synthesis. A successful
second synthesis at that root returns the same handle, with the
expected type and semantic membership. The second call can use any
recursive arm, budget and natural depth.

* [ZboWrite](meta/invert-zbo-write.proof) uses the checked write
  bound and preservation of the arena location to read column six
  in the new heap. [ZboStore](meta/invert-zbo-store.proof) applies
  this argument after all the constructor calls, so the earlier
  allocations may relocate the arena.
* [ZboTrail](meta/invert-zbo-trail.proof) permits any finite number
  of projected edits that exclude a new type write to this root.
  An edit may clear a memo. For a nonzero final entry,
  [ZboReturn](meta/invert-zbo-return.proof) traces the pointer back
  to the original write using the frame in both heaps.
* [ZboAfter](meta/invert-zbo-after.proof) carries the decoded term
  and its type along the syntax prefix. [ZboTyped](meta/invert-zbo-typed.proof)
  then establishes the same semantic judgment using the input and
  output views of the later hit.

The immediate case needs no assumption about an intervening history.
The later case requires reachability, the edit history and a nonzero
final memo. The next proof derives the write for histories
constructed by the projected dispatcher.

### Tracking recursor writes through registration

[ZbpChecked](meta/invert-zbp-checked.goal) starts with the
initialized arena, eleven successful registrations, a successful
parser call and synthesis of its result. The registration and
the final call both use `ZbmLayer`. A single decoder covers every
reachable view. When the parsed root is a REC row with the stated
constructor interpretations, synthesis returns the expected type.
It satisfies membership in every environment and `KIn` in the empty
context. The statement requires neither an empty memo nor an
earlier successful call supplied as a premise.

* [ZbpIndex](meta/invert-zbp-index.proof) associates each readable
  type pointer with a fact about its source. [ZbpSource](meta/invert-zbp-source.proof)
  records the actual save, its heap and the later edits that leave
  this root unwritten. A REC write also records the successful
  constructor graph. [ZbpExact](meta/invert-zbp-exact.proof) and
  [ZbpPublish](meta/invert-zbp-publish.proof) replace the fact at
  the written root and carry the others forward.
* [ZbpRun](meta/invert-zbp-run.proof) propagates this history through
  the recursive dispatcher. Only a branch that excludes REC can
  use the ordinary write rule. [ZbpMatch](meta/invert-zbp-match.proof)
  uses key preservation and an explicit separation law for the REC
  tag and motive level. [ZbpKnown](meta/invert-zbp-known.proof)
  retrieves the saved builder and transports the decoded type to
  the input heap. [ZbpSound](meta/invert-zbp-sound.proof) splits
  on the actual memo and handles both outcomes.
* [ZbpVector](meta/invert-zbp-vector.proof) maintains visibility
  through each push into the rule array. [ZbpBatch](meta/invert-zbp-batch.proof)
  uses the current array and rule count for each registration.
  [ZbpFirst](meta/invert-zbp-first.proof) carries that history
  through parsing to the first synthesis call. [ZbpPhysical](meta/invert-zbp-physical.proof)
  provides the initial history, preservation and decoder using the
  stated arena and key assumptions.

These results concern successful projected calls. Deriving those
calls from execution and extending the proof to later declarations
and requests remain open. See the [verification record](#checking-the-recursor-proofs).

### Typing the named recursors

[ZbqChecked](meta/invert-zbq-checked.goal) gives the independent
typing judgment `KHas` and the inference judgment `MrInf` for the
term decoded in the input heap and the type decoded in the output
heap. The term is a recursor at the indicated motive universe and
its type is [RcExpected](meta/recursor.proof). The same statement
proves membership for every environment and the empty-context
semantic judgment.

| Primitive | Tag | First field | Motive level |
| --- | --- | --- | --- |
| `ind` | 7 | 0 | `UvZero` |
| `rec` | 7 | 1 | `UvSucc UvZero` |

1. [Fixed entries](meta/invert-zbq-fixed.proof) select these two
   names, `Nat`, `succ`, `Prop` and `Type` from the generated
   `PkSmallFixed` table. [Code inversion](meta/invert-zbq-codes.proof)
   rules out other entries of `PkCodesAt` at each tag and payload.
   [ZbqEntry](meta/invert-zbq-entries.proof) uses the common
   dictionary law to recover their meanings.
2. [ZbqMotive](meta/invert-zbq-motive.proof) connects the first
   field to both the recursor and the sort in the constructed type.
   It uses `KHZero` to identify sort zero with the proposition set.
   The four [bound variables](meta/invert-zbq-indices.proof)
   follow from the index recurrence. [ZbqZero](meta/invert-zbq-zero.proof)
   derives the literal zero from the decimal reader's code law.
3. [ZbqLookup](meta/invert-zbq-signature.proof) uses the matching
   row of the [existing signature](meta/bootstrap.proof) and
   `MbAvailable` for any table obtained by `MrReach`.
   [ZbqStart](meta/invert-zbq-start.proof) constructs the empty
   extension for each initial signature. [ZbqDirect](meta/invert-zbq-direct.proof)
   combines the judgments with the semantic result. The conclusion
   of `ZbqChecked` gives both initial judgments directly.

The hypotheses still specify a successful projected registration,
parse and synthesis, the tag, zero second field and choice of first
field in the table above. They also include the arena and word
laws, dictionary, index and digit interpretations, PI and APP code
equations, `VTheory`, `VInfinity` and `KHZero`. The next stage derives
the fields from input bytes. The joint signature supplies the same
constant rows. This does not establish acceptance of an export,
agreement of the two formats or soundness of joint replay.

### Reading the two recursor names

[ZbrChecked](meta/invert-zbr-checked.goal) removes the three row
premises of `ZbqChecked`. It takes a projected parse in ordinary mode
after the rule batch, a natural cursor, a skip to the token, its
three bytes and a delimiter or end of input. It proves the exact
end cursor and the row fields. Given successful synthesis and the
same interpretation laws it gives the semantic, typing and inference
judgments above.

1. [ZbrSkip](meta/invert-zbr-skip.proof) proves uniqueness of the
   skip endpoint, including comments. [The token lemmas](meta/invert-zbr-token.proof)
   identify the name from the bytes and boundary.
2. [ZbrParse](meta/invert-zbr-parse.proof) inverts the parse tree.
   The [other parser arms](meta/invert-zbr-arms.proof) cannot match
   this token in ordinary mode. The resulting read uses the same
   cursor interval, state transition and returned handle.
3. [ZbrRead](meta/invert-zbr-read.proof) uses the generated fixed
   table and uniqueness of the selected entry. [ZbrPhysical](meta/invert-zbr-physical.proof)
   connects the emitted node to tag 7, the matching payload and the
   zero second field. The arena may reuse an existing node.

The first parse in a declaration reads its annotation. A successful
synthesis of a recursor there would still need to pass the sort
test. The following result places the recursor in the body instead.

### A first definition with a recursor body

[ZbsChecked](meta/invert-zbs-checked.goal) starts from an empty name
table, the projected rule batch and a `PyDef` command with successful
type probes and comparison. It uses one decoder across all heaps.
[ZbsCommand](meta/invert-zbs-command.proof) extracts the two parse
calls, the body cursor, closing delimiter and name write from that
command. The second parse uses the annotation's actual name storage
after the type probe. [ZbsInstalled](meta/invert-zbs-installed.proof)
recovers the new count of one and the four words of the first entry.
They store the name start and end, the body handle and the zero flag.

| State | Operation just completed | Fact used next |
| --- | --- | --- |
| `heap M` | Eleven rule registrations | The rule table and cache history hold. |
| `heap J` | Annotation parse, synthesis and sort probe | The annotation handle is visible. |
| `heap K` | Body parse | The body handle is visible. |
| `I` | Body synthesis | The inferred type handle is visible. |
| `W` | Successful comparison | Earlier rows still decode to the same terms. |

[ZbsTrace](meta/invert-zbs-trace.proof) connects these states.
[ZbsColumns](meta/invert-zbs-columns.proof) allows the backing vector
left by annotation binders. Given the skip, bytes and boundary for
`ind` or `rec` at the extracted body cursor, it recovers the token end
and REC fields. [ZbsRetain](meta/invert-zbs-retain.proof) preserves
the body and inferred type through the comparison. The judgments
in `ZbsChecked` refer to those handles decoded in `W`. They cover
both initial signatures and their `MrReach` extensions.

[ZbsExit](meta/invert-zbs-exit.proof) also gives the judgments at
the **declared type** when the two compared handles coincide. For
distinct handles this result only proves typing at the inferred
type. The next proof treats two comparison exits. The command
and successful operation traces are premises. In particular,
the theorem does not reconstruct those traces from an executable's
exit code, establish the concrete arena laws, or construct the later
theorems and requests needed for a complete accepted file. See the
[verification record](#checking-the-recursor-proofs).

### Comparing the declared and inferred types

[ZbtBody](meta/invert-zbt-body.goal) connects the preceding body
proof to two successful exits of the [projected comparison](meta/invert-t-code.proof).
For the initial small signature it derives `MrCompare` between the
declared and inferred types, the `MrRun` check at body synthesis entry
and the independent `KxHas` judgment and semantic membership at the
declared type in the comparison exit heap. The two input handles
may differ. This conclusion uses the extended calculus `KxHas`.
The earlier `KHas` result at the inferred type remains separate.

1. [ZbtEqual](meta/invert-zbt-equal.proof) inverts a successful
   `ZbbCompare`. Equality of the input handles gives a reflexive
   comparison and preserves the head cache log. Otherwise the two
   head calls must return the same handle. The second starts with
   the first call's output heap, budget and updated log.
2. [ZbtPair](meta/invert-zbt-pair.proof) transports both reductions
   to the final heap. A stable quotation gives them the same result
   there. [ZbtReduce](meta/invert-zbt-reduce.proof) specializes each
   reduction to a source without free locals. [ZbtMeet](meta/invert-zbt-meet.proof)
   uses the common result to derive comparison.
3. [ZbtKeep](meta/invert-zbt-keep.proof) proves preservation of the
   decoded terms by uniqueness of quotation. [ZbtFinish](meta/invert-zbt-finish.proof)
   uses the body decoded before synthesis, the inferred type decoded
   after synthesis and the comparison exit as three separate states.
   `ZbtRun` constructs the two events of the abstract small check.
   [ZbtChecked](meta/invert-zbt-checked.proof) derives the required
   head-call property from [ZaoFrame](meta/invert-zao-frame.proof)
   and returns an updated log.
4. [ZbtBody](meta/invert-zbt-body.proof) obtains the inference
   judgment from `ZbsChecked` on this command. It uses
   [MbSmallValid](meta/bootstrap.proof) for the initial constants.
   [ZbtSemantic](meta/invert-zbt-semantic.proof) applies the independent
   soundness theorem in the set model. The model premises include
   `VTheory`, `VInfinity`, `KHierarchy` and membership of `VInfinite`
   in the first type universe.

The additional hypotheses include a [head cache log](meta/invert-zan-history.proof)
through body synthesis, marks for the selected calls,
[ZaoData](meta/invert-zao-run.proof) for marked misses, absence of
free locals in both operands, tree stability and agreement with the
decoder. The preceding type cache history alone does not supply these
facts. Deriving them for the whole run remains open. The comparison
projection omits speculative application congruence and structural
comparison after unequal heads. A check of a whole file also needs
the remaining branches and the outer driver. See the
[verification record](#checking-the-recursor-proofs).

### Deriving the head history and recursive calls

[ZbuBody](meta/invert-zbu-body.goal) builds the history used by
`ZbtBody` from the operations of the first projected definition.
[ZbuLog](meta/invert-zbu-log.proof) starts empty. A step either
preserves the head cache or records a completed outer head call
with its argument, depth, heaps, budgets and result. A
[type cache write](meta/invert-zbu-tail.proof) preserves this
history, including the [sealed case](meta/invert-zbu-sealed.proof).
[ZbuPhysical](meta/invert-zbu-physical.proof) carries the invariant
through registration, reading the annotation, synthesis, the sort
check, reading the body and synthesis of its type. The resulting
history ends at comparison entry. The proof produces the set of
recorded calls before the choice of a semantic interpretation.
[ZbuReplay](meta/invert-zbu-replay.proof) then permits construction
of the semantic cache invariant from evidence about those calls.

[ZbvBody](meta/invert-zbv-body.goal) also constructs the set of
calls that need evidence. [ZbvMark](meta/invert-zbv-base.proof)
is the intersection of all relations containing the recorded calls,
both calls of each matching comparison pair and the recursive calls
of selected let and beta branches. A let adds the head call on the
opened body. A beta step adds both the function call and the call on
the opened body. [ZbvClose](meta/invert-zbv-close.proof) proves
closure, [ZbvLeast](meta/invert-zbv-data.proof) proves minimality
and [ZbvSubset](meta/invert-zbv-pair.proof) proves inclusion in the
projected head relation. The pair condition ranges over all matching
intermediate budgets and states in `ZbvBoth`. It does not identify
a unique execution. [ZbvLift](meta/invert-zbv-lift.proof) recovers
the guards, the replacement frame and the child marks needed for
the earlier semantic proof.

### Deriving the shape of a head reduction

[ZbwBody](meta/invert-zbw-body.goal) obtains the let and application
shapes in the entry heap. After reducing the function of an application
it reads the lambda in the heap the call returned.
[ZbwFetch](meta/invert-zbw-fetch.proof) bounds the tag and two
operand reads and transfers the logical row layout to the physical
heap. [ZbwDecode](meta/invert-zbw-tags.proof) distinguishes tags 9
and 11 from 10 using the word range. This establishes the depth
shift on the right child for the two binders. The application keeps
the depth unchanged. [ZbwRecover](meta/invert-zbw-data.proof)
uses visibility after replacement and the common decoder agreement
to recover a quotation of the opened result.

Two shared code equations in [ZbwNames](meta/invert-zbw-base.proof)
still identify the meanings of the let and lambda tags. For each
selected miss, `ZbwData` requires the row bounds and opening
traversal in `ZbwOpen`. Beta also requires
[ZamArg](meta/invert-zam-arg.proof), which handles a sort with
its successor type or a local with its table entry. The remaining
premises include the layout and dictionary, stability and agreement
of quotation, closed operands, the registration and command traces,
the token at the body cursor and the same model assumptions as
`ZbtBody`. The result gives typing and membership at the declared
type in the initial small signature for the two comparison exits
described above. See the [verification record](#checking-the-recursor-proofs).

### Deriving substitution and the let bounds

[ZbxPhysical](meta/invert-zbx-physical.goal) proves the following
fact independently of the interpretation of any recursor. Start in
a reachable physical heap with a visible body and argument. If the
projected replacement succeeds at depth zero in opening mode with
the head fuel limit, its result in the **exit heap** is the tree
obtained by opening the input body with the input argument.

1. [ZbxAlloc](meta/invert-zbx-alloc.proof) uses the actual fields of
   the returned row, its visibility and an edit with no cache write.
   It constructs the allocation contract on logical heaps using the
   layout, decoder and stability of the syntax trees.
2. [ZbxWalkFrom](meta/invert-zbx-walk.proof) replays the physical
   replacement on a paired logical heap. The earlier induction on
   replacement proves `BiRunOpen` there. Agreement of the views on
   live cells transports the two input trees and the output tree
   across the two pairs of heaps. The auxiliary decoder used for
   allocation does not occur in the traversal result.
3. [ZbxBeta](meta/invert-zbx-beta.proof) carries the argument from
   before the function call to the heap with the lambda. The body
   comes from that lambda. [ZbxBody](meta/invert-zbx-body.goal)
   consequently requires no local proof about the result of opening.
   It asks for stability on the logical heaps. [ZajStable](meta/invert-zaj-stable.proof)
   derives stability on the physical heaps.

[ZbyBody](meta/invert-zby-body.goal) eliminates the local let
premise. [ZbyLet](meta/invert-zby-let.proof) inverts a successful
projected head call at a let with a cold memo. Both opening guards
are checked on the entry heap. [ZbyFetch](meta/invert-zby-fetch.proof)
reads the field at offset three and [ZbyBound](meta/invert-zby-bound.proof)
derives the two row bounds. The body has at most one loose index
and the argument has none. One shared `BsTags` interpretation now
applies to all binders.

For beta, [ZbyInvoke](meta/invert-zby-invoke.proof) obtains the
guards for the intermediate heap returned by the function in a
successful projected branch. [ZbyData](meta/invert-zby-data.proof)
still requires them for **every** matching decomposition of a
selected call, together with `ZamArg`. The existential branch result
alone cannot supply this universal premise. The proof also retains
the representation, quotation and model assumptions and the limits
on the first command and its comparison. No theorem here recovers
those operations from a successful run of the file checker.

### Typing the argument of a beta call

[ZbzApplication](meta/invert-zbz-app.proof) applies the guard to
the heap returned by the function call that exposed the lambda.
The argument comes from the entry heap and the domain comes from
that lambda. [ZbzBound](meta/invert-zbz-bound.proof) uses the guard
on the returned heap and transports the argument back to entry.
[ZbzNeed](meta/invert-zbz-need.proof) restricts the obligation to
marked cold applications with a matching guard, opening call,
recursive head call and memo write. [ZbzPhysical](meta/invert-zbz-physical.goal)
connects the operations to the head history. [ZbzBody](meta/invert-zbz-body.goal)
takes the independent validity of each such argument as a premise.

For the two wrapped annotations in the kernel tests the argument
is itself the type of the recursor. Write `P` for the motive.
The step has type `Π n : Nat, P n → P (succ n)`. The two occurrences
of `n` sit at different depths because the induction hypothesis
binds another variable. [ZcaStepOpen and ZcaFamilyOpen](meta/invert-zca-nested.goal)
check the opening graphs with the exact shifts, including the motive
below three binders. The [row constructors](meta/invert-zca-join.proof)
compute the two maxima and trim the loose bound under a binder.
[ZcaGraph](meta/invert-zca-graph.proof) uses the same interpretation
of both trees and the argument throughout one substitution.

[ZcaProduct](meta/invert-zca-product.proof) reads the domain sort
and requires an opening and a typing derivation under the extended
context for every local value. [ZcaStep and ZcaTail](meta/invert-zca-stages.proof)
apply it to the induction hypothesis, step, base and result.
[ZcaType](meta/invert-zca-type.proof) rebuilds the literal
`RcExpected` term and discharges the empty context. The two
[required judgments](meta/invert-zca-type.goal) use the small
signature at any parameter `U`.

| Body | Motive | Sort of the whole recursor type |
| --- | --- | --- |
| `ind` | `Nat → Prop` | `Prop` |
| `rec` | `Nat → Type` | `Type1` |

Both use the set theory, index representation laws and an atom
for sort quotations. For `rec`, [ZcaHigh](meta/invert-zca-level.proof)
uses `UvFree` to prove that the outer domain strictly raises the
positive result level. These are derivations of `MrInf` for the
products themselves. Looking up the type of the recursor constant
alone would leave that step open.

[ZcaBody](meta/invert-zca-body.goal) can now take a closed argument
whose quotation is one of the two products and whose atomic domain
quotes its sort. [ZcbBody](meta/invert-zcb-body.goal) specializes this
to a match with the actual inferred tree. It first obtains the
recursor type from the synthesis result and its preservation across
comparison. [ZcbRecover](meta/invert-zcb-recover.proof) transports
the quotation of the inferred tree. [ZcbShape](meta/invert-zcb-match.proof)
uses the tree match to transfer that quotation and closure to the
argument. The declared-type comparison and semantic membership
are derived after that transfer.

The remaining `ZcbMatch` condition allows the earlier sort and
local cases. For a recursor product the argument tree must equal
the inferred tree at the synthesis exit and the atomic domain
must denote the sort for the body's motive level. The statement
requires this condition at every selected application. It still
assumes the projected first definition, the common heap and
quotation laws, closed comparison operands, the two supported
comparison exits and the stated foundations. The full parser,
execution and joint replay obligations remain open.

### Recovering the argument match from heap reads

[ZccBody](meta/invert-zcc-body.goal) moves the product branch of
`ZcbMatch` down to [a comparison and three reads](meta/invert-zcc-match.proof).
The [observation](meta/invert-zcc-lift.proof) is required only when a
marked application reaches the guarded beta step and completes the
recursive call and memo write. The existing sort and local branch
remains available.

The argument belongs to the heap at entry to the application. The
inferred type belongs to the heap after synthesis. Neither heap is
assumed to precede the other. [ZccMarks](meta/invert-zcc-marks.proof)
places the exits of all marked calls before the comparison exit.
It covers [the earlier log](meta/invert-zcc-roots.proof),
[both comparison heads](meta/invert-zcc-both.proof) and
[recursive let and beta calls](meta/invert-zcc-step.proof).
[ZccThrough](meta/invert-zcc-before.proof) includes the call entry.
[ZccTransfer](meta/invert-zcc-transfer.proof) transports the two
trees to this common heap and uses equality of the handles there.

[ZccSelect](meta/invert-zcc-select.proof) recovers the payload and
level pair from the spelling witness. The observed lambda domain
has tag 1, second field zero and first field zero for `ind` or two
for `rec`. [ZccRead](meta/invert-zcc-read.proof) uses the frame to
decode the live row. [ZccProduct](meta/invert-zcc-product.proof)
uses the [dictionary](meta/invert-zcc-type.proof) and
[quotation inversion](meta/invert-zcc-atom.proof) to establish
the required atom and sort. [ZccPhysical](meta/invert-zcc-physical.proof)
supplies the heap properties for the physical allocator.

This result still requires the observations at the selected sites.
It does not establish them by running the wrapped examples.

### Excluding free locals from both operands

[ZcdBody](meta/invert-zcd-body.goal) replaces the two closure
hypotheses with [ZaVar](meta/invert-za-leaf.proof). This law says
that if a live row on the logical heap represents a local variable,
it has the local tag and the first field gives the variable's serial.
It is a representation assumption. It allows the proof to rule out
free locals on branches that build only atoms, bound indices and
binary terms. A bound index under a binder is distinct from a
free local, including a local with serial zero.

[ZcdDeclared](meta/invert-zcd-declared.proof) extracts the first
annotation read from the declaration command. The parser constructs
a tree containing no locals. Synthesis and the sort check preserve
that property up to the entry of the body parser.

[ZcdRec](meta/invert-zcd-rec.proof) follows the twenty node calls
in the recursor type constructor. [ZcdBind and ZcdMake](meta/invert-zcd-make.proof)
carry visibility and closure of earlier handles across subsequent
calls, including calls that return an existing row.
[ZcdMiss](meta/invert-zcd-miss.proof) carries the result through the
cache write. On a hit [ZcdKnown](meta/invert-zcd-known.proof) follows
the recorded save back to its originating heap. The recursor tag
there identifies the graph to replay. [ZcdInferred](meta/invert-zcd-inferred.proof)
combines the two cases.

[ZcdPhysical](meta/invert-zcd-physical.proof) transfers the declared
type into the heap at synthesis exit and establishes both closure
facts there. The result still assumes the projected operations,
the application observations, shared quotation and stability,
the other representation laws and the stated foundations. The
remaining work includes deriving the call histories and the
representation laws from production execution.

### Identifying the recursor in the body

[ZceBody](meta/invert-zce-body.goal) treats the case where the body
handle of a first definition has tag 7 in the heap immediately after
parsing. Given this observation, the theorem produces the position of
the token after skipping whitespace and comments, the exact endpoint
three bytes later, the delimiter, and the payload and universe selected
by those bytes. The same witnesses are used in the comparison, typing
and membership conclusions.

[ZceRules](meta/invert-zce-rules.proof) instantiates the parser induction
with a [tree of calls](meta/invert-zce-base.proof) that records how the
last node was obtained. The application loop can return its accumulator.
[ZceApply](meta/invert-zce-apply.proof) handles that case separately
from a loop that built at least one application. At the outer call
[ZceNoFork](meta/invert-zce-fork.proof) rules out a binary root by
reading the result tag, even if interning reused an earlier row.
[ZceTag](meta/invert-zce-tag.proof) recovers the emitted tag of an atom.

[ZceOrigin](meta/invert-zce-origin.proof) excludes literals and local
lookups. A global lookup would need an index below zero at this
first definition. For a fixed name [ZceName](meta/invert-zce-name.proof)
leaves the two recursor spellings. [ZceLex](meta/invert-zce-lex.proof)
extracts the bytes of `ind` or `rec` from the actual slice. They select
payload zero and universe zero, or payload one and the successor
universe respectively. [ZceChecked](meta/invert-zce-checked.proof)
uses [ZceParse](meta/invert-zce-parse.proof) on the body call taken
from the same declaration trace. The proof needs no uniqueness
assumption about two executions of that command.

### Constructing the syntax trees

[ZcfBody](meta/invert-zcf-body.goal) constructs a map from heap states
and handles to syntax trees. [ZcfBuild](meta/invert-zcf-base.proof)
starts with a constant atom and applies a row operation for any given
natural number of steps. [ZcfModel](meta/invert-zcf-decode.proof)
chooses one step beyond the word index bound. The construction and
the two laws below precede the layout premise. Showing that this
depth suffices for the required layout is still open.

* [ZcfPreserve](meta/invert-zcf-stable.proof) proves by induction on
  the depth that the tree of each live handle stays the same across
  a heap prefix. At the next step the old syntax key is preserved.
  Heap closure ensures that both of its child handles were live.
  This gives `ZzStable` for the constructed map.
* [ZcfVars](meta/invert-zcf-local.proof) uses
  [constructor discrimination](meta/invert-zcf-shape.proof) to
  exclude the initial atom, bound indices, ordinary atoms and forks
  when the result is a local. The [tag dispatch](meta/invert-zcf-read.proof)
  then requires tag 3 and returns the first field as the serial.
  [ZcfRow](meta/invert-zcf-key.proof) connects the two fields of the
  syntax key to the corresponding physical reads. This gives `ZaVar`.

The same field equations give `ZbpTags` when two keys agree.
[ZcfDecide](meta/invert-zcf-test.proof) uses comparison of natural
indices and the word inverse to justify the two alternatives of
the selector. The field projections and the selector equations
remain representation premises. The proof still needs agreement
between these trees and the term decoder, the application observations,
the projected execution and the foundational assumptions.

### Proving the row equations at the chosen depth

[ZcgBody](meta/invert-zcg-body.goal) proves that one more step of the
tree decoder leaves the tree at any live handle unchanged. In this
step the decoder reads the key and applies its tag operation to the
two decoded children. Both sides of this equation use the same heap.
The proof supplies the equation for every reachable logical heap
and every corresponding physical heap before requesting `KzLayout`.

[The invariant](meta/invert-zcg-base.proof) quantifies over all row
counts consistent with the current vector layout and all decoding
depths at least as large as the count. Three facts preserve it.

* [ZcgZero](meta/invert-zcg-zero.proof) calculates the result of the
  tag comparisons on the all-zero key. [ZcgSeed](meta/invert-zcg-seed.proof)
  reads that key from initialization. The only live handle is the
  sentinel and its tree is the chosen initial atom at every depth.
* [ZcgUpdate](meta/invert-zcg-update.proof) handles an unchanged live
  domain. The prefix preserves the syntax key. Applying tree stability
  at the given depth and at its successor transfers the equation.
* A fresh allocation [strictly increases the count](meta/invert-zcg-moves.proof).
  [ZcgNext](meta/invert-zcg-next.proof) obtains a predecessor depth
  sufficient for the old heap. [ZcgAdvance](meta/invert-zcg-advance.proof)
  uses the old equations for the two children, which were already
  live in the old heap. This gives the equation for their parent
  after one more decoding step.

[ZcgTrace](meta/invert-zcg-trace.proof) applies these results to the
projected initialization, edits, isolated counter increments and node
calls. [ZcgUniform](meta/invert-zcg-uniform.proof) bounds the count by
one plus the word index bound. [ZcgLogical](meta/invert-zcg-logical.proof)
uses the history of reachable arenas. [ZcgTransfer](meta/invert-zcg-transfer.proof)
then uses equality of the interpreted heaps.

### Deriving the tree layout from the key

[ZchStep](meta/invert-zch-base.proof) rewrites the equation for a
live row using the observed tag and first operand. [ZchLeaf](meta/invert-zch-leaf.proof)
distinguishes bound variables from local constants. For a binary
row [ZchPointers](meta/invert-zch-pointers.proof) identifies both
stored projections with the operands. [ZchFork](meta/invert-zch-fork.proof)
and [ZchShape](meta/invert-zch-shape.proof) give the application
case and the three cases where a binder scopes the second child.

[ZchLayout](meta/invert-zch-layout.proof) constructs `KzLayout`
from these facts, child visibility and the stored loose bound.
[ZchBody](meta/invert-zch-body.goal) spells out those two remaining
premises for the particular tree selected by the depth proof.

### Excluding sentinel children

The zero row is live at initialization and has no syntax.
A test of liveness alone therefore cannot justify using a binary
operand as a term. [The constructor](kernel.mkt) rejects a zero
operand of PI, LAM, APP and LET before the budget check. Zero is
still a legal scalar in a leaf. The direct unit test tries the
three invalid pairs for each binary tag, checks the unchanged
length and budget, and exercises insertion, reuse and synthesis.

[rows.mkt](rows.mkt) recognizes the guard in the source.
[nodestore.mkt](nodestore.mkt) checks the generated tests and
early return before the budget read in every mode. The driver
compares its guard projection to [ZciCheck](meta/invert-zci-check.proof)
before replay. This projection interprets the four comparisons
using `KzLeaf`. The translation and the correspondence of the
word tests to this predicate are in the trusted boundary.

1. [ZciAllowed](meta/invert-zci-gate.proof) derives the permitted
   cases from a successful command. [ZvNode](meta/invert-zv-node.proof)
   retains this condition across physical relocation. [ZciTarget](meta/invert-zci-target.proof)
   recovers the two nonzero facts for a logical binary call.
   `ZtInner`, `ZvInner` and `ZciRaw` preserve the earlier inner
   projections. The new `ZtNode` and `ZvPhysical` constrain both
   histories used by the main theorem.
2. [ZciIssued](meta/invert-zci-base.proof) transfers the facts to
   the key. [ZciBegin](meta/invert-zci-seed.proof) handles the
   sentinel, [ZciIdle](meta/invert-zci-stay.proof) handles edits
   and [ZciAllocate](meta/invert-zci-allocate.proof) handles both
   interning outcomes. [ZciFlow](meta/invert-zci-flow.proof)
   propagates the resulting invariant through the command history.
3. [ZciKids](meta/invert-zci-kids.proof) combines nonzero operands
   with closure and the classification of live rows. [ZciFamily](meta/invert-zci-family.proof)
   derives visibility for each reachable heap. [ZciLogical](meta/invert-zci-logical.proof)
   specializes the result to the projected logical command.

[ZciBody](meta/invert-zci-body.goal) no longer assumes child
visibility or the tree shapes. It still requires the loose bound
at offset three, key and selector laws, agreement with the term
decoder and the outstanding execution and semantic premises.
No theorem here shows that the previous unguarded model satisfied
the stronger invariant.

### Metadata of an inserted row

[ZcjAppend](meta/invert-zcj-append.goal) starts at the successful
`ZtInsert` command. For a binary row it assumes the two older
operands have correct metadata and that each column four lies in
the old buffer. It proves `BiRow` for the new tree by reading offsets
three and four relative to the returned handle in the published
heap. It also retains the reserve, address, capacity, bucket,
metadata execution and result facts.

* [ZcjCopy and ZcjReserve](meta/invert-zcj-copy.proof) transport
  the child bounds to the buffer used after reserve.
  [ZcjColumn](meta/invert-zcj-column.proof) identifies the addresses
  in the checked additions with the two structural offsets.
* [ZcjRecover](meta/invert-zcj-recover.proof) instantiates the
  continuation in `ZpMeta` with equality to both recorded words.
  Inverting the metadata execution recovers their computation.
  [ZcjLeaf](meta/invert-zcj-leaf.proof) handles the checked successor
  for a bound index, the serial number of a local, and zero for
  inactive fields.
* [ZcjTrim](meta/invert-zcj-trim.proof) keeps the right loose
  bound for application. Under a binder, it maps zero to zero and
  a successor to its predecessor. [ZcjBranch](meta/invert-zcj-branch.proof)
  proves both maxima. [ZcjValue](meta/invert-zcj-value.proof) applies
  these facts to the actual tag and reads.
* [ZcjPosted](meta/invert-zcj-posted.proof) binds both computed
  words to the store sequence. [ZcjStored](meta/invert-zcj-stored.proof)
  reads them after all eight writes and the disjoint bucket update.

The insertion proof alone leaves open the bounds of the children
and the survival of earlier rows. The next result discharges both
obligations on the logical heaps.

### Preserving the bounds of all syntax rows

[ZckBody](meta/invert-zck-body.goal) removes the `ZchBounds`
premise of the selected recursor theorem. [ZckLogical](meta/invert-zck-logical.goal)
derives that premise on every heap reachable through the guarded
logical constructor. The induction in [ZckFamily](meta/invert-zck-family.proof)
uses the same history as the live-row and bucket invariants.
[ZckGood](meta/invert-zck-base.proof) records the stronger property
needed for insertion. Both fields in the heap, read at offsets
three and four, satisfy `BiRow` for the chosen quotation of each
live syntax handle.

* [Initialization](meta/invert-zck-seed.proof) has only the sentinel.
  [ZckSame](meta/invert-zck-same.proof) transfers the row assertion
  through the raw view of each heap. It uses each buffer's own length.
  This covers [counter increments](meta/invert-zck-tick.proof) and
  search hits.
* The earlier `EzKept` predicate preserves columns zero, one, two
  and seven. [ZckCells](meta/invert-zck-cells.proof) separates the
  two metadata reads from the actual writes to columns five and six.
  [ZckEdit](meta/invert-zck-edit.proof) recovers the original live
  handle, key and tree. [ZckMemo](meta/invert-zck-memo.proof)
  uses this for the weak-head store, synthesis tail and bounded
  type write in the history.
* [ZckRequest](meta/invert-zck-request.proof) combines the
  [key and freshness result](meta/invert-zck-route.proof) with
  [the bucket search](meta/invert-zck-run.proof) for the same call.
  [ZckChildren](meta/invert-zck-children.proof) uses the nonzero
  guard and the input liveness facts to obtain the child bounds
  from the old heap. [ZckDecode](meta/invert-zck-decode.proof)
  identifies the constructed tree with the quotation at the result.
* [ZckInsert](meta/invert-zck-insert.proof) applies `ZcjAppend` and
  transports its actual heap and handle through the exit relation.
  [ZckPublish](meta/invert-zck-publish.proof) proves the initialized
  prefix survives reserve, eight stores and publication. [ZckCommit](meta/invert-zck-commit.proof)
  identifies the new buffer base by the scan. [ZckLift](meta/invert-zck-lift.proof)
  splits the live handles between that one new row and the copied prefix.

The proof still uses the heap representation, key projections,
selector laws and the relation between the quoted tree and the
decoded term. It does not derive the complete call history from
execution of either production entry point.

### Finite bound indices

[ZclRange](meta/invert-zcl-indices.proof) requires the edge
projections of BOUND to be zero for natural payloads up to and
including the bound. It requires a successor equation only **below**
the bound. The greatest index has no outgoing successor obligation.
[ZclIndex](meta/invert-zcl-index.proof) proves the de Bruijn
interpretation by induction inside this interval. [ZclRead](meta/invert-zcl-read.proof)
transports the result to a stored word through its index and round trip.

The recursor constructor needs only indices zero through three.
[ZbqDirect](meta/invert-zbq-direct.goal) and the 21 later results
through [ZckBody](meta/invert-zck-body.goal) that used the unbounded
hypothesis now use that finite interval. [ZclRestrict and ZclNarrow](meta/invert-zcl-restrict.proof)
recover the required interval from the original law or any larger
interval. This keeps the original mathematical lemmas available.
It does not assume that a wrapping word represents all natural numbers.

### Agreement between trees and decoded terms

[ZcmLogical](meta/invert-zcm-logical.goal) derives a quotation
judgment for every visible handle on a reachable logical heap where
the decoder equations hold. [ZcmInduct](meta/invert-zcm-induct.proof)
uses the stored tree's row derivation. Its induction hypothesis covers
every visible handle for the same subtree, including shared children.
It never assumes that the tree uniquely determines a handle.

* [ZcmTag](meta/invert-zcm-tag.proof) splits binary constructors from
  leaves. [ZcmScalar](meta/invert-zcm-scalar.proof) uses the first
  operand of LOCAL as the serial. [ZcmBound](meta/invert-zcm-bound.proof)
  uses the finite range and an explicit law that the unused operand
  has no effect. [ZcmLeaf](meta/invert-zcm-leaf.proof) uses the atom
  dictionary for the remaining leaf tags.
* [ZcmBinary](meta/invert-zcm-binary.proof) applies the two induction
  hypotheses to the actual operands. [ZcmBind](meta/invert-zcm-bind.proof)
  obtains the binder shape for PI, LAM or LET. [ZcmFork](meta/invert-zcm-fork.proof)
  combines the decoded children in order, including the application case.
* [ZcmTransfer](meta/invert-zcm-transfer.proof) uses the paired history
  and locality of the heap view to transfer the result to the physical
  heap. [ZcmBody](meta/invert-zcm-body.goal) applies it to the tree and
  decoder selected in the proof. It derives the small interval for
  the recursor from the bound on all word indices.

This removes the global quotation hypothesis for the selected
declaration. The proof still depends on uniform equations for the
constructors, labels and dictionary. The interpretation of local serials
is fixed for the decoder in question. The range must cover the decoded
word payloads, not just the number of allocated arena rows.

### Compact and archive keys

[The specialized key type](meta/invert-zcn-type.proof) takes two
selectors. [ZcnKey and ZcnAKey](meta/invert-zcn-key.proof) apply the
compact and archive selector respectively to four words. The enclosing
reader determines the format. This distinction matters even when the
fourth word is zero. For example, tag 7 is REC in the compact format
and LET in the archive. [ZcnDisjoint](meta/invert-zcn-compare.proof)
uses the encodings of zero and one to distinguish the two constructors
for arbitrary payloads. No claim of coverage for arbitrary functions
of the key type is needed.

[The store proofs](meta/invert-zcn-store.proof) read the projections
of the source-derived row stores. The compact key has a zero fourth
word even when the loose bound at offset three is nonzero. The archive
uses the third operand there. [The gate proofs](meta/invert-zcn-gate.proof)
recover the requested fields after a successful lookup. They also
prove equality of each field from equality of constructed keys.
[ZcnBody](meta/invert-zcn-body.goal) instantiates the compact recursor
theorem with these projections and supplies the tag and payload law
by reduction.

For archive comparisons, [the cache predicate](meta/invert-zcn-equiv.proof)
requires the archive selector, the EQUIV tag and a zero final operand.
[ZcnSchema](meta/invert-zcn-compare.proof) proves the ordered pair
schema from the encoding of tag 16. [ZcnHit and ZcnNew](meta/invert-zcn-compare.goal)
apply this to old and newly allocated slots. They retain the reachability,
recursive comparison and slot inspection hypotheses. The reader checks
the source literal, while agreement between the mathematical word
encoding and the distinguished tag remains a premise. The dependency
edges of a syntax row still depend on its format and constructor.

### Reading a successful comparison from memory

A compact row has no archive comparison slot. The two selectors
in [ZcoNoKey](meta/invert-zco-compact.proof) return the encodings
of zero and one. The archive predicate would make them equal on a
compact key. [ZcoNoCompact](meta/invert-zco-compact.goal) applies
this contradiction to the live row view. [ZcoCompactWrites](meta/invert-zco-writes.goal)
therefore needs just the type and head pointer clauses to establish
all three clauses of the write invariant.

For an archive, [ZcoRead](meta/invert-zco-read.goal) and
[ZcoRecover](meta/invert-zco-recover.goal) prove both directions
between an ordered match and a live row whose first four fields
satisfy the projected archive gate for EQUIV, the two operands and
zero. [ZcoMemo](meta/invert-zco-memo.proof) reads the comparison
status at offset six. [ZcoOne and ZcoYes](meta/invert-zco-status.proof)
use the code equations for empty, success, failure and pending.
Inversion requires that the status be one of those four codes.
The forward direction only needs the observed success word.

[ZcoInvert](meta/invert-zco-invert.goal) eliminates a comparison
cache hit to obtain a live row with the exact ordered key and status
one. [ZcoPositive](meta/invert-zco-positive.goal) derives the hit from
such a row. It requires no assumption that the cache entries are true.
[ZcoSound](meta/invert-zco-sound.goal) adds the reachability of the
signature and cache. It derives declarative equality and equality of
denotations in every environment satisfying the context.

The signature, reachable cache, row and memo views, encoding of the
tag and four flag equations are explicit inputs. The proof does not
establish them for every call to `equal` in [terms.mkt](terms.mkt)
or handle a fresh recursive comparison by reasoning from its own
pending slot.

### Comparison status across archive updates

The `status` mode of [the source reader](reflect.mkt) reads the
`EQUIV` constant and the body of [equal](terms.mkt). It extracts
the two operands of `intern`, the tests on the status at offset six,
the operands passed to `compare` and the pending, failure and success
values. [Three contracts](meta/invert-zcp-source.goal) check the
resulting predicates under arbitrary substitution. The write
predicate describes allowed writes. It forgets their ordering and
does not establish that a particular execution performs them.

[ZcpReach](meta/invert-zcp-history.goal) proves two invariants by
induction. The cache is reachable under the logical cache rules, and
each live comparison row contains one of the four status words.
The required conclusion expands the permitted histories.

* [Initialization](meta/invert-zcp-initial.goal) starts with the
  sentinel as the only possible live cell and excludes an EQUIV tag there.
* [Allocation](meta/invert-zcp-alloc.proof) uses the archive row written
  by `intern`. Its two memo slots start at zero. Growth and the view
  of the previous rows preserve existing answers.
* [A status update](meta/invert-zcp-step.proof) replaces just column six.
  [ZcpTarget](meta/invert-zcp-target.proof) recovers the ordered key
  and the new flag for that cell. [ZcpWon](meta/invert-zcp-won.proof)
  splits on the cell index. A win elsewhere was already present.
  At the edited cell, pending and failed writes cannot win. A successful
  write requires both operands to be live and a local comparison
  derivation in the state **before** the write. The written result
  cannot supply this premise. [ZcpCommit](meta/invert-zcp-commit.goal)
  also preserves the two pointer caches.
* [Other changes](meta/invert-zcp-move.goal) must account for new
  pointer entries and preserve the tag and status of each surviving
  comparison. [ZcpIdle](meta/invert-zcp-idle.proof) proves that these
  conditions imply the comparison clause of the cache update.

[ZcpInvert](meta/invert-zcp-invert.goal) recovers all three return
tests from a logical comparison hit. In the forward direction,
[ZcpSound](meta/invert-zcp-sound.goal) derives declarative and semantic
equality for a successful stored comparison. Its inputs include the
operation history and the signature history. It needs no separate
assumption of cache reachability or of the four possible stored values.

The next stage derives the logical effect of individual status stores
from flat vector operations. Remaining work includes proving that
successful recursive calls supply
[the local derivation](meta/invert-zcp-finish.proof), and connecting
the row, memo and decoder views to execution. The index laws, tag
equation, separation from syntax keys and four equations interpreting
status words as flags are still hypotheses. Source extraction and the
HOL checker remain trusted.

### Archive comparison on a flat vector

[ZcqPosition](meta/invert-zcq-position.goal) starts with a live row
index, an eleven-word stride and an address codec that round-trips
below the used length. It proves that decoding the base and adding
six gives a position strictly inside the vector prefix.
[ZcqAssign](meta/invert-zcq-assign.goal) converts the assignment
by encoded address to an update of exactly one index. Words in
unused capacity need no preservation law.

[ZcqFinite](meta/invert-zcq-finite.goal) excludes every other live
row and column from that update. [ZcqSix](meta/invert-zcq-pack.goal)
packs the eleven words with the changed status. In particular,
the link at eight and the words at nine and ten keep their values.
[ZcqRaw](meta/invert-zcq-raw.goal) derives liveness and the entire
logical update, including preservation of other rows. Its two
vector views share a layout for the duration of the assignment.

[ZcqRead](meta/invert-zcq-read.goal) identifies the status read at
the computed position. [ZcqHit](meta/invert-zcq-hit.goal) combines
the four physical key comparisons with the three status tests.
[ZcqTrace](meta/invert-zcq-trace.goal) translates histories of
these physical status writes to the operation histories above.
[ZcqSound](meta/invert-zcq-sound.goal) concludes declarative and
semantic equality from such a history and the final comparison reads.

This still assumes that the execution yields the displayed history,
including the vector views, the allocation and other update cases,
the pre-write comparison derivations, and the assignment by encoded
address. In particular, the proof starts with the row returned by
the search. It does not show that every search, allocation or
generation reset produces the required layout or that a raw Makoto
vector write implements the assignment relation.

### Comparison updates in the backing heap

[ZcrPacked](meta/invert-zcr-row.goal) starts at the decoded address
and reads the eleven successive words. It proves agreement with the
row obtained by slicing the physical vector at the corresponding
index. [ZcrImage](meta/invert-zcr-image.goal) uses the field
equations for the state to recover the key and memo views.
Column six supplies the head pointer and the comparison status.
The row tag determines which observation applies. Column seven
holds the type pointer.

[ZcrStore](meta/invert-zcr-store.goal) derives the vector assignment
from a single functional heap update at the translated address
of `key + 6`. The independent conclusion expands the effect on
each live word. [ZcrApart](meta/invert-zcr-apart.goal) shows that
a second vector retains its contents when its used addresses are
disjoint from the archive vector.

[ZcrTrace](meta/invert-zcr-trace.goal) takes histories whose status
transitions use this update. The same heap interpretation gives
the states before and after each store. [ZcrSound](meta/invert-zcr-sound.goal)
then derives declarative equality and equality of denotations for
a cache hit, with the final observations expressed as heap reads.
The assignment and row views follow from the representation, pointer
and address selection laws.

A complete execution proof still has to establish these laws, justify
the functional update from the generated store, and derive the
history from the evaluator. Allocation, other updates, the signature,
the flag encoding and recursive comparison successes still have
explicit premises.

### Fresh comparisons before the success write

The `compare` mode of [reflect.mkt](reflect.mkt) recognizes the body
of `compare` in [terms.mkt](terms.mkt). It projects the successful
branches into four relations. [Four source contracts](meta/invert-zcs-source.goal)
require their operands, directions and alternatives independently.
The projection keeps sufficient conditions for equality. It omits
unsuccessful attempts and does not assert which branch will run.

[ZcsInduct](meta/invert-zcs-tree.goal) eliminates a finite tree of
comparisons. A child can use identical handles, a successful cache
entry or another branch. [ZcsFinish](meta/invert-zcs-fresh.goal)
requires live operands and an actual branch at the root. In particular,
a successful write cannot be justified by citing that write as a leaf.
[ZcsSupply](meta/invert-zcs-input.goal) accepts a cached result or a
completed head or type call with an open derivation, a reachable
starting state and paths through its return to the state being read.

[ZcsStep](meta/invert-zcs-branch.goal) proves equality in that state.
It uses congruence for applications and binders, paired reductions
for alignment, a reduction for numeral expansion and a comparison
of the propositions for proof irrelevance. [ZcsProp](meta/invert-zcs-prop.goal)
also requires typing evidence and a head decoding to `Sort 0`.
[ZcsTrace](meta/invert-zcs-trace.goal) replaces the open comparison
judgment on a successful status write with this tree. [ZcsNew](meta/invert-zcs-new.goal)
derives declarative and semantic equality **before** the write.
[ZcsSound](meta/invert-zcs-sound.goal) covers a later successful read.

The executable still has to produce the branch evidence. A cached
type or a call to `known_type` needs a typing justification. The
binder cases need comparisons under the extended context. Function
eta currently uses the same decoded domain on both sides, so an
execution with merely convertible domains needs an additional proof.
[ZcsFields](meta/invert-zcs-fields.proof) compares applications of
a common decoded root. It does not justify expanding an arbitrary
record into a constructor applied to its projections.

### Nested calls to archive equality

The `call` mode of [reflect.mkt](reflect.mkt) reads `equal` and emits
`ZctRun`. [ZctSource](meta/invert-zct-source.goal) states the relation
independently. It distinguishes identical handles, a successful
cache read with unchanged memory and a successful comparison on
a cache miss. The miss can reuse a row or allocate one.
[ZctIntern](meta/invert-zct-intern.goal) preserves the input operands,
reachability and the cache invariant across that choice.

[ZctCall](meta/invert-zct-call.goal) follows one miss. A zero status
rules out both a pending entry and a successful hit. The first write
to `key + 6` stores three. [ZctBegin](meta/invert-zct-mark.goal) shows
that this marks the entry as pending and cannot establish success.
[ZctSpanOk](meta/invert-zct-span.goal) proves by induction that a
finite interval of allocations, framed updates to the type and head
caches, and nested calls preserves this key and its pending status.
A nested call begins on a vacant row. [ZctDistinct](meta/invert-zct-miss.goal)
therefore derives a different address. [ZctNested](meta/invert-zct-nested.goal)
uses the same distinction for the child's final write, even across
further recursion. A failed child may write two. Writing one needs
a fresh comparison tree for its own operands before the write.

After the interval the parent has its original pending key, and the
positive branch requires its own tree. Both writes are functional
heap edits with explicit address and representation laws.
[ZctFresh](meta/invert-zct-fresh.goal) restores the input state from
before interning. [ZctEqual](meta/invert-zct-equal.goal) proves the
memory comparison contract for all three projected successes.
[ZctSound](meta/invert-zct-sound.goal) derives declarative equality
and equality of denotations in every valid stack for the terms
decoded **at entry**. The statement retains the hierarchy, reachable
signature, initial history, live operands, encoding laws and
successful projection as premises.

There is no theorem yet turning every successful execution into this
projection. In particular the history, the interval of effects and
the comparison tree must come from the same execution. The projection
abstracts the budget, level mutations, diagnostics and failed searches.
The reader and the implementation of the independent proof checker
remain trusted. This result alone cannot certify either complete
acceptance path or their joint replay.

### Archive body checks and joint replay

[ZcuPath](meta/invert-zcu-path.goal) constructs a memory path and
proves the exit status invariant for a complete interval given only
the initial status invariant and the representation laws.
[ZcuEffects](meta/invert-zcu-effects.goal) turns a projected positive
equality call into such an interval. It groups the pending store,
all nested calls and the success store into one complete operation.
[ZcuInitial](meta/invert-zcu-initial.goal) starts with the sentinel,
the initial decoding and no cache hits. It derives reachability and
clean status fields from an interval ending at the input to `check`.

[ZcuCheck](meta/invert-zcu-check.goal) follows the archive order in
[terms.mkt](terms.mkt). Inference reads the subject and returns a
handle to the inferred type. Equality starts in that exact heap,
with that handle first and the declared type second. Liveness of
the declared type follows along the synthesis interval. The proof
uses the successful branch of `MsArchive` to obtain `MmCheck MsArchive`
and preserves the cache invariant. [ZcuStep](meta/invert-zcu-step.goal)
also obtains reachability at return for another check under the
same signature. [ZcuArchive](meta/invert-zcu-accept.goal) derives
the check from `ZcuRun`, which includes the initial prefix.

[ZcuBody](meta/invert-zcu-body.goal) gives independent typing
(`KxHas`) and semantic membership for the same subject and declared
type at entry, under a valid signature. [ZcuSound](meta/invert-zcu-sound.goal)
obtains signature validity from a valid base, an earlier sequence
and an extension using these projected checks. Sealing a theorem
still needs its proposition and universe checks.

[ZcuWalkOk](meta/invert-zcu-walk.goal) repeats the archive loop with
[ZcuAction](meta/invert-zcu-action.proof) at each index. It derives
`MaAccepted` for the same declaration values, types and updates.
[ZcuStandalone](meta/invert-zcu-standalone.goal) concludes both
`KtDeclaration` for every visited index and `MaResult`, including
validity of the final signature and exclusion of a closed derivation
of `KAbsurd`. [ZcuJoint](meta/invert-zcu-joint.goal) applies the walk
to the final graph of [GsSound](meta/graph-sound.goal). The bound is
the length after appending the translated declarations. It retains
the declarative judgments and the connection between closed requests
and the corresponding input bytes.

All of these statements are conditional. In particular, `ZcuCall`
requires an open inference derivation at the state before equality.
The prefix and interval must be supplied even for nested calls.
The walk still needs the declaration type and sort checks, valid
primitive and inductive rows, and a connection to the graph produced
by the reader. It does not prove that a zero process exit supplies
those witnesses or that all heaps in different actions belong to one
execution.

### Observing the inferred type at offset seven

Both successful paths of `infer` in [terms.mkt](terms.mkt) return
the type recorded at `t + 7`. One returns a nonzero cache hit.
The other writes the inferred handle there after the final checks.
[ZcvSlot](meta/invert-zcv-slot.proof) specifies the observation in
the heap at return, with a live row address, a syntax key, an
eleven-word stride and a nonzero value equal to the returned handle.

[ZcvRead](meta/invert-zcv-read.goal) bounds the seventh offset
in the used vector. [ZcvSlotOk](meta/invert-zcv-slot.goal)
turns the physical read into a logical pointer for that same row.
[ZcvCached](meta/invert-zcv-cached.goal) uses coherence of a reachable
state to derive liveness of the result and the open inference
judgment. [ZcvInfer](meta/invert-zcv-infer.goal) obtains the memory
path and reachability from the interval ending at that read.
[ZcvBody](meta/invert-zcv-body.goal) applies this result to the first
operand of equality and obtains typing and membership for the input
terms. In particular, this proof does not read the separate
`known_type` slot at offset ten.

[ZcvActionOk](meta/invert-zcv-action.goal) uses one initial state per
declaration. It joins the intervals of type inference, head reduction
and subsequent operations into the prefix for checking the body.
The declared type and the body each use their own return observation.
[ZcvStandalone](meta/invert-zcv-standalone.goal) and
[ZcvJoint](meta/invert-zcv-joint.goal) use this evidence throughout
the final walk. The judgment at each step concerns the signature
before that step's update.

The result removes the separate inference premise at the two return
sites. It still needs proof from execution of the slot observations,
syntax and liveness, and of the intervals. In particular the update
rule in [ZctSpan](meta/invert-zct-span.proof) requires a derivation
in the state *before* any new positive type or head answer is stored.
Reading the new slot cannot discharge that obligation. Head reduction,
branch evidence for comparisons, signature validity at initialization,
the reader and the machine representation laws remain open.

### From the archive inference guards to the returned type

The `infer` mode of [reflect.mkt](reflect.mkt) reads the successful
paths through the entry and exit of [terms.mkt](terms.mkt). It emits
three definitions. `ZcwCache` reads the nonzero slot on a hit.
`ZcwVacant` records the opposite test before any recursive call.
Both test the loose variable count at offset four. `ZcwExit` tests
the candidate and its loose count, performs the selected heap update
and relates the returned word to the candidate. A represented
poststate for that heap is an explicit premise.

[ZcwFresh](meta/invert-zcw-fresh.proof) justifies a new type pointer
in the state immediately **before** writing it. Its proof uses only
hits already present there and earlier calls. The decoded alternatives
are [finite sorts, locals, shifts and signature entries](meta/invert-zcw-atom.proof),
[application](meta/invert-zcw-app.proof), the two [let](meta/invert-zcw-let.proof)
cases and [products and lambdas](meta/invert-zcw-binders.proof).
The binder cases quantify over openings with a fresh local and require
the local subcalls under the corresponding typing hypothesis.
A constant or literal needs evidence for its decoded type in the
signature. No alternative directly handles the production `PROJ` arm.

[ZcwStore](meta/invert-zcw-store.goal) bounds the physical assignment.
[ZcwRaw](meta/invert-zcw-raw.proof) and [ZcwWrite](meta/invert-zcw-write.proof)
recover the updated row and the exit word. The other ten columns and
every other row in the used range are unchanged.
[ZcwTypes](meta/invert-zcw-types.goal) accounts for every type pointer
in the poststate and [ZcwHeads](meta/invert-zcw-heads.goal) recovers
each head pointer from the prestate. [ZcwPublish](meta/invert-zcw-publish.proof)
therefore supplies the final operation and the slot observation together.
[ZcwInferOk](meta/invert-zcw-infer.goal) handles both a hit and a miss.
[ZcwStandalone](meta/invert-zcw-standalone.goal) and
[ZcwJoint](meta/invert-zcw-joint.goal) use this inference for declaration
types and for their bodies when present.

### Ordered child calls in an archive application

[ZcxSequence](meta/invert-zcx-sequence.goal) connects the end of each
call to the start of the next. It derives the interval and the decoded
application branch from inference of the function, head reduction of
that type, a check of the argument against the domain, and opening
the codomain with the same argument. [ZcxChecked](meta/invert-zcx-checked.proof)
recovers the argument check's effects and transports its judgment to
the end of opening. [ZcxApplication](meta/invert-zcx-application.goal)
combines the entry read, those calls and the reflected exit. The
backing heap used for the exit can differ from the entry heap.

[ZcxSound](meta/invert-zcx-sound.goal) proves declarative typing and
semantic membership for a projected inference under a valid signature
and the displayed foundational and representation hypotheses.
[ZcxResult](meta/invert-zcx-result.goal) specializes this to the
application path. The term is decoded at entry and the returned type
at exit. Reading both in the initial state would miss a new allocation.

The source reader checks the order of the arms and the surrounding
control flow. It treats the computations inside the arms as opaque.
The separate projections for application, let and binders supply some
of their rules. The execution proof must still produce the child
witnesses, head and opening effects, live result and decoding equations.
It must justify the heap representations, signature, declaration walk
and mapping from executable code to the projected operations. A
successful production run alone does not yet supply these premises.

### The archive head cache

The `hcache` mode of [reflect.mkt](reflect.mkt) reads
[head](terms.mkt) through the common return. After the depth and
budget checks, a nonzero loose index count at offset four fails.
A nonzero word at offset six returns immediately. On a miss, the
application fast path stores and returns its nonzero answer. The
common store and return have no such test. Two constant branches
return directly without that store. The reader checks the shape of
these exits and leaves the computations inside the arms opaque.

[ZcyHit](meta/invert-zcy-hit.goal) reads offset six of a syntax row.
A comparison row uses that offset for status, so the proof needs the
row distinction. [ZcyPublish](meta/invert-zcy-publish.goal) follows
the write through the backing heap. It preserves the status of
comparisons and existing type pointers. The new head pointer needs
a justified answer before the write. The [branch proof](meta/invert-zcy-branches.proof)
covers identity, opening a let, rebuilding an application and beta
reduction. It uses the opening relation and, for beta, typing of the
argument. It also needs the returned handle to be live.

[ZcyHeadOk](meta/invert-zcy-head.goal) derives both the effects and
the head judgment from the projected path and a history reaching
its entry. [ZcySound](meta/invert-zcy-sound.goal) gives declarative
and semantic equality under its signature and model assumptions.
[ZcyResult](meta/invert-zcy-result.goal) uses this step when checking
an application. [ZcyStandalone](meta/invert-zcy-standalone.goal)
and [ZcyJoint](meta/invert-zcy-joint.goal) use it in the declaration
type check. The body still needs the earlier call evidence.

### Recursive head calls and a product cache hit

[ZczTree](meta/invert-zcz-tree.proof) quantifies over relations closed
under a single node. [ZczInduct](meta/invert-zcz-tree.goal) uses this
induction principle with the property that every history reaching the
node supplies its head judgment and effects. A let extends the history
through opening before the recursive call. For beta, the first child
reduces the function. The next interval covers rebuilding and opening.
The second child reduces the opened body. The proof carries the first
answer across those later effects. [ZczRoll and ZczUnfold](meta/invert-zcz-roll.goal)
construct and expose one layer of a tree.

[ZczCold](meta/invert-zcz-cold.goal) constructs a tree for the default
store on a product row. The physical tag is four and the two cache
guards read zero. Round trips for codes four and sixteen separate
the row from a comparison. The store writes the row handle at its own
offset six. [ZczRemember](meta/invert-zcz-remember.goal) proves the
offset four guard survives and a nonzero handle gives a cache hit.
[ZczRepeat](meta/invert-zcz-repeat.goal) obtains both head judgments
and the history between calls. Neither judgment nor a tree is a
premise. The representation and decoder after the store still are.

[ZczStandalone](meta/invert-zcz-standalone.goal) and
[ZczJoint](meta/invert-zcz-joint.goal) take finite trees for the
declaration type checks. These trees certify conversion. They do
not characterize execution or prove normalization. For instance,
the identity arm and a direct return alone allow a vacant let to
retain its handle. Proving which constant branches can return
directly requires their guards. A failed fast evaluation may have
already reduced operands and changed the cache before the function
call. The original application tree starts the function at entry.
The [extended tree](#operand-calls-before-a-slow-application) handles
one or two earlier operand calls.

### Default dispatch in the archive head function

The `fall` mode of [reflect.mkt](reflect.mkt) reads the archive
`node` definition, checks the product code and extracts the four
branch codes from [terms.mkt](terms.mkt). It reuses the guard and
store definitions from the `hcache` run on the same source.
[ZdaOpen](meta/invert-zda-open.goal) expands this path into the tests
at offsets four and six, the excluded tags, the write and the answer.
With no matching arm, `out` retains its initial value `t`.

[ZdaSkip](meta/invert-zda-skip.goal) uses the round trips for the
five tag codes to show that a product skips LET, CST, APP and PROJ.
[ZdaChoose](meta/invert-zda-choose.goal) constructs the projected path
from the two zero guards, product code, round trips and representation
of the heap after the write. [ZdaOnce](meta/invert-zda-once.goal)
rules out a second default miss for the same nonzero handle on
that updated heap, for any tag taking this path.

[ZdaRepeat](meta/invert-zda-repeat.goal) recovers both head judgments
and a hit on the returned handle from the product path.
[ZdaSound](meta/invert-zda-sound.goal) derives declarative equality
and equality of denotations in each admissible environment. The
projection includes the poststate representation. The proof still
requires the decoder at exit, the prior history, the signature and
model premises and the physical word and layout laws. The source
reader checks a restricted syntax. Establishing these premises from
the actual machine execution, including successful budget checks,
remains open. A tag test alone does not establish that a decoded
term is a dependent product.

### Operand calls before a slow application

In [evaluate](terms.mkt) a failed fast path can return zero after
calling `head` on one operand or both. For example, the first
result might be a numeral and the second a different kind of term.
Both calls can have modified the heap before evaluation of the
function begins.

[ZdbEffects](meta/invert-zdb-probe.goal) derives an interval from
the original entry to the end of the operand calls. The second
operand uses the first operand's result state and extended history.
[ZdbExtend](meta/invert-zdb-extend.goal) prepends this interval to
the remaining branch. [ZdbStep](meta/invert-zdb-step.goal) keeps
the two cache guards and the row evidence at the original entry.
The remaining calls see the state after the operand reductions.

[ZdbTree](meta/invert-zdb-tree.proof) permits the ordinary rule or
the rule with operand calls at every depth. [ZdbLift](meta/invert-zdb-tree.goal)
embeds the earlier trees. [ZdbRoll](meta/invert-zdb-roll.goal)
handles an ordinary parent with a child that used the new rule.
[ZdbStore](meta/invert-zdb-store.goal) constructs a resumed tree
with a common store, allowing a new buffer and length after the
calls. [ZdbInduct](meta/invert-zdb-induct.goal) derives the head
path, interval and reduction for any valid history reaching entry.
[ZdbSound](meta/invert-zdb-sound.goal) uses the earlier interpretation
to obtain declarative equality and equality of denotations.

These are proofs about the effects of supplied operand calls.
The tree does not determine which operands `evaluate` selects,
whether they are numerals, which operation it tries or whether
the fast path returns zero. The next step derives these details
from a projected zero return.

### Zero returns from the arithmetic evaluator

The `calls` mode of [evaluate.mkt](evaluate.mkt) reads the
[evaluator](terms.mkt), the accessors and the constants for CST,
APP and NUM. It shares the parser with the numeric projection.
[ZdcFirst](meta/invert-zdc-scan.goal) proves the selected slot is
below six, its operator matches and its flag is set when instantiated
with the source tests. Every earlier slot failed. Reaching the end
requires failure at all six slots. Duplicate operator IDs are allowed.

A head call can change the heap before testing the result tag.
[ZdcOperands](meta/invert-zdc-args.goal) distinguishes a nonnumeric
first result, a nonnumeric second result and two numeric results.
It takes each tag from the corresponding return state and both
payloads from the second state. [ZdcReasons](meta/invert-zdc-stop.goal)
separates the sum bound, product bound, exponent cap and overflow
at an earlier checked power iteration. The last case uses the same
`EvStep` as the numeric projection. Slots three through five cannot
reach an arithmetic stop.

[ZdcNonzero](meta/invert-zdc-insert.goal) distinguishes an interner
result from the zero signal. A successful search visits a nonzero
row. A fresh allocation cannot be the already live sentinel.
[ZdcZero](meta/invert-zdc-zero.goal) inverts a projected zero return
under this distinction. It excludes the immediate successor return
and recovers either an unchanged heap or the ordered operand calls.
[ZdcStore](meta/invert-zdc-store.goal) constructs the parent tree
using the original cache miss, this evaluation and the continuation
through the common store. [ZdcSound](meta/invert-zdc-sound.goal)
derives declarative equality and equality of denotations.

The proof assumes the projected execution ending in zero. It still
needs the correspondence of physical reads, arithmetic, the operator
table and calls to the actual run. The observer abstracts a successful
intern by its return path and heap evidence. This suffices to exclude
it from the zero cases. The separate proofs of numeric results require
the qualification and word laws in [EvCallSound](meta/evaluate.goal).
These results have yet to account for all successful fast returns
in the head cache and throughout the declaration walk.

### Opening a lambda in the archive head function

The `beta` mode of [reflect.mkt](reflect.mkt) reads the application
branch of [head](terms.mkt#L416) after a cache miss. It checks the
tag constants, accessors, depth increments, the body of `tick`
and both stores. It projects
the path on which evaluation returns zero and the function reduces to
a lambda. It skips the bodies of unselected alternatives.

[ZddRead](meta/invert-zdd-read.goal) recovers the guards, calls and
return decision in order. [ZddIncoming](meta/invert-zdd-incoming.goal)
accounts for changes made by evaluation. [ZddHead](meta/invert-zdd-env.goal)
gives the next heap interval and liveness of the reduced function.
[ZddRebuilt](meta/invert-zdd-intern.goal) supplies the exact application
key. The [search proof](meta/invert-zdd-found.proof) uses the links and
comparison at the returned row. The [allocation proof](meta/invert-zdd-fresh.proof)
uses growth and the written fields.

[ZddPath](meta/invert-zdd-path.proof) reads the application at entry
and the lambda after rebuilding. It uses the history to decode both
and the rebuilt row at the same later state. [ZddMove](meta/invert-zdd-info.goal)
transports an opening across the final interval. When opening returns
the rebuilt handle, [ZddFinish](meta/invert-zdd-finish.proof) uses
application congruence. Otherwise it uses argument typing, substitution
and the recursive call starting from the state after opening.
[ZddStore](meta/invert-zdd-store.goal) recovers the evidence for the
common store, including output liveness. [ZddSound](meta/invert-zdd-sound.goal)
proves declarative equality and equality of denotations.

The statement assumes the selected source path with its child trees,
a represented input and store, the initial history, search or
allocation evidence, the opening interval with live handles and
substitution, and the signature, word and foundational hypotheses.
The two `ZddForm` decoder laws quantify over all field values,
including padding and handles outside the live rows.

Both `ZddSound` and `ZdeSound` require an extra premise when the
opened and rebuilt handles differ. [ZcsInput](meta/invert-zcs-input.proof)
must supply inference evidence for the argument at the **exact
lambda-domain handle**. The [head branch](terms.mkt#L444) performs
no such test. Application inference calls [check](terms.mkt#L859)
against the domain of a product and can succeed with a different,
convertible inferred type. The general proof must connect the product
and lambda domains and justify conversion in this branch.

### Early returns from opening an archive term

The `early` mode of [reflect.mkt](reflect.mkt) projects
[open_term](terms.mkt#L170) and the first two successes in the
opening arm of [subst](terms.mkt#L140). [ZdeRead](meta/invert-zde-read.goal)
checks the selector for column four independently of its generated
name. Success requires a body loose bound at most one and an argument
bound of zero. The initial call passes both handles in order, sets
closing to false and starts at index and depth zero.

[ZdeRun](meta/invert-zde-run.goal) works at any natural binder index.
When the body bound is at most that index, pruning keeps the body.
Otherwise the second early return requires a variable with a matching
index and returns the argument. Both cases give a `BiRunOpen`
derivation and identify the result with one of the two inputs.
[ZdeInputs](meta/invert-zde-inputs.proof) transports liveness and
quotation along that equality.

[ZdeOpening](meta/invert-zde-opening.proof) combines the wrapper
guards, traversal and quotations with the unchanged represented
arena to supply the opening required by the lambda branch.
[ZdeSound](meta/invert-zde-sound.goal) handles either outcome of the
final comparison in [ZddSound](meta/invert-zdd-sound.goal). This
does not establish that both can occur in a real arena. It requires input
representation facts in `ZdeRows`, including the loose bounds,
variable decoding and quotations. It no longer assumes an opening
graph for these cases. The represented arena omits the work budget.
The reader checks the call and body of `tick`. Success decrements
the budget and preserves the arena. It skips the closing arm and
recursive suffix structurally. Successful execution, including the
budget check, still has to imply the projected path and input facts.
The cache and recursive cases of substitution remain open.

### Checking the argument up to conversion

[ZdfSound](meta/invert-zdf-sound.goal) proves both equalities for
the returned value when the checked product domain and the lambda
domain may have different handles. [ZdfEarly](meta/invert-zdf-early.goal)
uses the two early opening paths. Neither theorem requires the
inferred type of the argument to be the lambda-domain handle.

1. [ZdfDomain](meta/invert-zdf-domain.proof) converts an earlier
   completed check into a declarative typing derivation. It moves
   the checked argument and product domain to the observation heap,
   then uses a comparison of the two domains and the conversion rule.
   [ZdfArgument](meta/invert-zdf-argument.goal) selects the archive
   check. The proof needs the earlier check and comparison witnesses
   and preservation of the two decoded terms. It does not construct
   them from the application inference code.
2. [ZdfHead](meta/invert-zdf-head.goal) interprets a child head
   tree in declarative equality. It moves each endpoint from its own
   heap to the common observation heap. [ZdfCase](meta/invert-zdf-case.proof)
   uses congruence if the two handles match. Otherwise it combines
   the converted typing, opening and child equalities in the beta rule.
3. [ZdfPath](meta/invert-zdf-path.proof) connects that result to the
   original application and derives stability at the store.
   [ZdfExit](meta/invert-zdf-exit.proof) follows the write to offset
   six through the represented backing heap. It derives a prefix and
   uses stability to recover the decoded value of the returned word.
   [ZdfStore](meta/invert-zdf-store.goal) concludes declarative equality.
   The semantic conclusion follows from [KxAgreement](meta/elaboration.proof)
   under the hierarchy and signature assumptions.

This proof concerns the result of one call. The earlier machine
invariant asks for a head judgment valid for every interpretation
of the machine rules. The conversion step here uses the declarative
rules, so the theorem does not establish that invariant for the new
cache entry. Its child calls still require `ZdbTree`.

### Reusing a head result after argument conversion

[ZdgEarly](meta/invert-zdg-early.goal) follows the application through
the write and a subsequent cache hit. It covers the two early returns
from opening. [ZdgSound](meta/invert-zdg-sound.goal) takes the opening
relation as a premise. Both prove declarative and semantic equality
to the original input under the same signature and hierarchy hypotheses.

1. [ZdgComplete](meta/invert-zdg-basis.proof) interprets inference as
   typing and both head reduction and successful comparison as equality.
   A new entry needs two live handles and a derivation of equality
   **before** the store. [ZdgCarry](meta/invert-zdg-carry.proof) moves
   the preceding machine history into this interpretation. The reverse
   implication is not used.
2. [ZdgSpan](meta/invert-zdg-span.goal) and
   [ZdgState](meta/invert-zdg-history.goal) transport the original
   syntax row and its decoding to the point of the write.
   [ZdgStore](meta/invert-zdg-store.proof) combines the converted
   argument proof with the backing heap update at offset six.
   It preserves the represented comparison statuses even when the
   answer is zero.
3. [ZdgSlot](meta/invert-zdg-slot.proof) derives the next load from
   the write when the loose bound was zero and the result is nonzero.
   [ZdgAnswers](meta/invert-zdg-read.proof) gives typing for hits
   on inferred types and equality for heads and positive comparisons.
   [ZdgLater](meta/invert-zdg-keep.goal) allows intervening steps
   justified under the same interpretation. The later result may
   have a different handle.

The proof requires a represented heap and a decoder for the poststate.
For a later load it needs a path of justified updates and evidence of
a hit. Establishing those paths for arbitrary nested calls remains open.

### Checking a cached type against a domain

[ZdhEarly](meta/invert-zdh-early.goal) replaces the completed check,
domain comparison and two preservation premises in `ZdfChecked` with
observations of the arena and its history. It applies to cached
inference followed by a comparison that leaves the arena unchanged.

* [ZdhInfer](meta/invert-zdh-infer.proof) uses the zero loose bound
  and nonzero type slot at offset seven. The returned type is the
  left operand of the comparison against the expected type.
  [ZdhSeen](meta/invert-zdh-guard.proof) allows identical handles.
  On a cache hit it requires the EQUIV tag, ordered operands, zero
  fourth field and a successful status at offset six. The guard
  excludes pending, empty and negative entries.
* [ZdhCached](meta/invert-zdh-cached.proof) takes both reads from one
  represented image and constructs the projected `MsArchive` check.
  [ZdhCheck](meta/invert-zdh-checkrun.proof) proves typing for an
  arbitrary completed archive check under the declarative cache
  invariant. [ZdhReuse](meta/invert-zdh-reuse.goal) applies this to a
  later check of the original input. Its conclusion uses the expected
  type at the later check, which may have been allocated since entry.
* [ZdhLink](meta/invert-zdh-link.proof) uses the earlier machine
  invariant at the argument check. It joins the interval up to the
  head call with [the interval of the call](meta/invert-zdh-interval.goal)
  to preserve the argument and product domain. It compares the product
  and lambda domains using the same heap image as the pending head
  store. Only the recursive branch requires this evidence.

The two domain handles may differ. The proof still needs evidence that
the earlier check occurred with the stated operands, that the lambda
domain is live and that the indicated comparisons succeed. A matching
row by itself does not show that interning selected that row.

### Checking the body of an archive declaration

[ZdiStandalone](meta/invert-zdi-standalone.goal) and
[ZdiJoint](meta/invert-zdi-joint.goal) derive the preceding archive
and joint conclusions with two changes to the body check.

1. [ZdiExpected](meta/invert-zdi-expected.proof) derives liveness of
   the expected type from the inference of the declaration type,
   the recursive head call that reveals its sort and the intervening
   arena updates. The body check no longer supplies this as a premise.
2. [ZdiCallOk](meta/invert-zdi-call.proof) links the body inference
   result to the comparison against the declared type.
   [ZdiRead](meta/invert-zdi-read.proof) reconstructs the projected
   comparison from the physical row and status guards.
   [ZdiEqual](meta/invert-zdi-equal.proof) retains the direct return
   and the fresh comparison with its pending and success writes.
   [ZdiImage](meta/invert-zdi-image.goal) constructs the two calls
   from a single image when both operations can finish by reading.

[ZdiActionOk](meta/invert-zdi-action.proof) uses the check only when
the declaration has a body. [ZdiWalkOk](meta/invert-zdi-walk.proof)
retains every declaration index and signature update. In joint mode
the resulting declarations and the checked queries refer to the
same final graph. Constructing this walk, the graph and the call
observations from executable replay remains open.

### Finding the comparison row

[ZdjSound](meta/invert-zdj-sound.goal) proves the projected body
call, declarative typing and semantic membership for a cached
inference followed by a positive comparison lookup. It takes the
status read **after** interning and proves that the matching key
and status were present **before** the call. The proof uses the
following facts about [the archive arena](terms.mkt).

1. [ZdjBucket](meta/invert-zdj-bucket.proof) follows one bucket from
   the start of a generation. Its initial stamp must differ from the
   current serial. Its old address may be arbitrary. A publication
   writes the new stamp and the address of a fresh row. Other steps
   preserve both words and retain old live rows.
   [ZdjLinks](meta/invert-zdj-links.proof) derives validity of the
   link at offset eight by induction from the initial sentinel.
   Appends use `RwLinkStep`. Other updates preserve liveness and
   each link on a live nonzero row.
2. [ZdjFound](meta/invert-zdj-find.proof) rules out a successful
   search on an inactive bucket. On the active branch it follows
   the finite `RwSeek` derivation to a live row passing the archive
   gate for the exact ordered operands. [ZdjBlank](meta/invert-zdj-blank.proof)
   rules out success on a newly allocated comparison row because
   the store writes zero to offset six.
3. [ZdjRetain](meta/invert-zdj-retain.proof) recovers the unchanged
   arena on the remaining branch. [ZdjKey](meta/invert-zdj-key.proof)
   and [ZdjStatus](meta/invert-zdj-status.proof) recover the row
   index, the four key fields and the guarded read in the represented
   buffer. [ZdjPair](meta/invert-zdj-pair.goal) connects the lookup
   to the return slot of inference.
4. [ZdjLive](meta/invert-zdj-live.proof) derives liveness of the
   expected type from a coherent comparison hit or from the inferred
   type when the handles coincide. The two reads supply the body
   call via `ZdiImage` and the typing proof via `ZdhCheck`.

The theorem takes the selected bucket position, the two histories,
the traversal or fresh write, and the cache and representation
invariants as premises. It does not reconstruct the hash arithmetic,
generation changes, collision walk or writes from machine execution.
The expected type and subject are both decoded in the entry state.

### Publishing a bucket and its collision link

[ZdkSound](meta/invert-zdk-sound.goal) derives the two histories
used by `ZdjSound` from one [ordered trace](meta/invert-zdk-trace.proof)
starting at a generation boundary. The trace admits fresh rows and
writes to the two memo fields. Its initial bucket heads may be
arbitrary. It requires a different stamp on each initial bucket.

* The [source check](meta/invert-zdk-source.proof) compares the
  projected selection, search and two stores against their contracts.
  The [pair update](meta/invert-zdk-update.proof) publishes a live
  row in the chosen bucket and preserves both words in every other
  bucket. The proof uses a two-word stride and case analysis on
  equality of bucket indices.
* The [growth proof](meta/invert-zdk-grow.proof) uses the eleven-word
  stride, layouts and word range to establish freshness and retention
  of live addresses. [The link proof](meta/invert-zdk-link.proof)
  reads the old head only when the stamp matches. Otherwise it
  derives a zero link. [Memo writes](meta/invert-zdk-touch.proof)
  preserve links at offset eight.
* [ZdkAttempt](meta/invert-zdk-intern.proof) obtains the lookup
  alternatives from the result of interning. The positive status
  eliminates a fresh row. The typing and membership conclusions
  refer to the subject and expected type at entry.

This proof uses the selected index, represented heaps, initial arena,
cache invariant, trace and interning result. The projection checks
the hash expression syntactically. It does not derive the index or
the finite search from machine arithmetic or loop execution.

### Bounding stamps across archive resets

The [generation reader](generation.mkt) checks the `Work` layout,
`SIZE`, `STRIDE`, the start of `run` through the initialization
guard and the bodies of `initialize` and `reset`. It projects the
slot payload, initial serial and increment. [ZdlSource](meta/invert-zdl-source.proof)
checks these operations against the expected functions.

[ZdlFilled](meta/invert-zdl-begin.proof) starts from an empty
vector with virtual zero padding and follows individual pushes.
[ZdlStep](meta/invert-zdl-step.proof) proves that publishing a pair
preserves a bound on every bucket stamp, including those at
unselected indices. [ZdlEpoch](meta/invert-zdl-epoch.proof)
carries the bound and serial representation across a sequence
of generations using the trace above. Each reset starts with the
previous slot vector and can start a different arena.

[ZdlFresh](meta/invert-zdl-fresh.proof) shows that the next serial
differs from all stamps when the word encoding round-trips through
that next value. [ZdlSound](meta/invert-zdl-sound.goal) uses this
result to discharge the initial stamp premise of `ZdkSound`.
The count is the number of resets, which may exceed the number
of declarations. The projection does not count the calls in the
driver or prove the machine bound.

### Preserving links across four memo columns

[ZdmSound](meta/invert-zdm-sound.goal) derives the cached body
check from [one trace](meta/invert-zdm-trace.proof) that includes
initialization, resets, publication and individual memo writes.
The number of resets and the current serial are separate outputs
of the trace. A single range condition covers the count through the
last reset. Each [reset](meta/invert-zdm-reset.proof) establishes
a new bucket history. Each [publication](meta/invert-zdm-append.proof)
preserves the bound on stamps and advances the bucket and link histories.

In [terms.mkt](terms.mkt), offset six holds a head or status,
seven holds an inferred type, nine caches `light` and ten caches
`known_type`. [ZdmKeep](meta/invert-zdm-keep.proof) uses the
eleven-word stride to show that writing any of these offsets in
one row preserves offset eight in every row. [ZdmFrame](meta/invert-zdm-frame.proof)
transfers the result from the finite vector to live handles in
the represented arena. [ZdmTouch](meta/invert-zdm-touch.proof)
uses it to preserve both histories.

The theorem needs the projected trace and interning result, the
word bound, the representation and cache invariants and the
foundational and signature premises. In particular, the theorem
does not establish that execution produces the trace. Preserving
a collision link says nothing about the correctness of a cached
value at offset nine or ten.

### Bounding resets by the declaration vector

[ZdnEntry](meta/invert-zdn-entry.goal) proves the word range through
the reset at entry to a live declaration. It needs the range of the
declaration vector, its 25-word stride and two projected histories.
The first counts the block pass against a graph with one sentinel.
The second counts a prefix of the declaration pass starting at row
one. Each declaration incurs one reset and may incur another on
each of six qualification attempts. Allowing either branch at each
attempt gives an upper bound independent of the test results.

[ZdnMatch](meta/invert-zdn-match.proof) and
[ZdnBlocks](meta/invert-zdn-blocks.proof) charge the first reset
of each block to the nonempty type list and the remaining resets
to the constructors. Plain additions need no block resets. This
puts the starting count strictly below the declaration count.
[ZdnPay](meta/invert-zdn-pay.proof) reserves one word per remaining
row and uses the stride to cover up to eight increments on the
next row. [ZdnPartial](meta/invert-zdn-partial.proof) completes a
partial qualification loop with skips, so the bound also applies
before qualification finishes.

[ZdnSweepOk](meta/invert-zdn-sweep.proof) carries the declaration
index, signature and reset count together. It passes the final
length back to the earlier steps. For a cached comparison after
inference, [ZdnBridge](meta/invert-zdn-compare.proof) uses the
count to obtain the bucket and link histories and the key of
the positive result. [ZdnSound](meta/invert-zdn-sound.goal)
applies the entry bound to the earlier cached type proof. [ZdnStandalone](meta/invert-zdn-standalone.goal)
and [ZdnJoint](meta/invert-zdn-joint.goal) use the sweep in the two
archive proofs. The joint count includes the native additions.

The reset count shared by the sweep and the memo trace still has
to come from the same execution. Word representability of the
actual vector, heap and cache invariants, inference, the fresh
comparison witnesses and the earlier semantic premises remain
assumptions.

### Reading back the family group

[ZdoEmit](meta/invert-zdo-view.proof) records changes to the group
column and four columns of block metadata. A plain declaration
appends one group slot with value zero. A block appends three
lists of declarations with the current block ID, followed by the
initial row and the three list lengths in the projected field order.
Each push specifies the new entry and preserves all earlier entries.
It makes no claim about later slots.

[ZdoBatchView](meta/invert-zdo-batch.proof) transports the list of
group IDs to any extension of the column. [ZdoView](meta/invert-zdo-view.goal)
uses that result backwards through all the appends, producing a
table over the final columns. Independently, [ZdoRun](meta/invert-zdo-run.proof)
advances the block index and reset count together. The checker
computes the family row by adding the constructor and recursor
counts to the start. It looks up the group field of this row to
select the block again.

[ZdoFamily](meta/invert-zdo-family.goal) proves that the two additions
together reach the start of the type list and that this row names the
original block. The nonempty type list supplies the group field.
The proof allows zero constructors or recursors. [ZdoRows](meta/invert-zdo-rows.proof)
inverts one block step per block record to derive the combined
history used in the reset bound. [ZdoWalk](meta/invert-zdo-walk.proof)
recovers the block guards from that same pass. [ZdoStandalone](meta/invert-zdo-standalone.goal)
and [ZdoJoint](meta/invert-zdo-joint.goal) consume these results
given projected appends through the final declaration count.

### Preserving imported groups through joint replay

[ZdpCarry](meta/invert-zdp-carry.proof) uses the library, proof
and request loops in `GsRun`. Composition of the three memory
extensions yields both `j ≤ t` and preservation of column six for
every imported row below `j`. This argument uses the input layout,
decoding and word assumptions. It needs no prior acceptance of
the archive. [ZdpExtend](meta/invert-zdp-extend.proof) transports the
three lists to the final column and extends the table with the
plain rows up to `t`.

[ZdpJoint](meta/invert-zdp-joint.goal) needs an append history
only up to the import boundary. The group fields in this history
come from the imported memory `K`. The block pass reads the final
memory `G`, as do the tag, type and value projections used by the
declaration pass. [ZdpStandalone](meta/invert-zdp-standalone.goal)
takes a single flat declaration vector. Its independent claim spells
out tag, type, value and group at offsets 0, 4, 5 and 6.

The append history, block pass and declaration sweep remain
premises. The readers check selected operations and project the
lengths, reset counts and field order. A proof must still relate
these histories and the four block columns to the physical writes,
reads and control flow of the successful parser and checker.

### Closing a local in the inferred type of a lambda body

[LzWalk](meta/invert-l-walk.proof) proves by induction that a successful
projected closing call preserves earlier syntax and performs
`BiRunClose`. [LzAdvance](meta/invert-l-advance.proof) uses the maximum
free identifier at offset four to skip older subtrees. A matching
handle becomes a bound index at the current depth. Other leaves keep
their syntax. The two child calls thread the heap and budget through
reuse or allocation of the parent. [LzExample](meta/invert-l-example.goal)
constructs a match at depth zero from field reads, budget and a
successful BOUND constructor call. [LzUndo](meta/invert-l-undo.goal)
uses a second successful call that opens the result in the heap left
by closing. It proves equality of trees, allowing different handles.

[LzSound](meta/invert-l-sound.goal) starts just after inference of
the body type. [LzTail](meta/invert-l-tail.proof) extracts the closing
traversal and PI constructor call. [LzPi](meta/invert-l-pi.proof)
relates the stored row to the domain read before closing and the
codomain read after closing. [LzType](meta/invert-l-type.proof)
derives machine inference, declarative typing and semantic membership
under the same model assumptions as `KzSound`. The final theorem
also establishes reachability of the returned heap.

The domain must be closed and have a sort derivation. `LzCalls`
requires the body inference to hold under a typed local in every
interpretation of the machine rules. For each local value, `LzBody`
supplies a decoder, an opening of the body, its inferred type and
agreement on a common codomain. [LzEach](meta/invert-l-body.proof)
uses the same physical traversal for all these decoders to derive
the required abstraction. The proof still needs unique local
identifiers, correct row metadata, layout and constructor contracts,
including the returned BOUND tree and PI row key. Deriving those
premises and the earlier judgments from production calls remains open.

[MzSound](meta/invert-m-sound.goal) discharges `LzCalls` and `LzBody`
for a specific [local typing rule](meta/invert-m-under.proof).
The domain and body handles are read in heap `B` before opening.
[MzDomain](meta/invert-m-domain.proof) derives closedness of the domain
from its loose field. Opening with the fresh local returns handle `w`
in heap `J`. [MzOpen](meta/invert-m-open.proof) builds the local's row
and quotation. The body inference returns type handle `t` in heap `h`.
[MzFamily](meta/invert-m-family.proof) requires a decoder for each
local value and an inference under the hypothesis that this value
inhabits the domain. This premise mentions neither the closing result
nor the PI handle.

[MzExact](meta/invert-m-exact.proof) inducts over the structural closing
traversal. A hit becomes a bound index with a [unique translation](meta/invert-m-index.proof).
Every other free variable has the same value in both environments.
The [binary case](meta/invert-m-fork.proof) uses the same shift policy
for both translations. This yields equality of the quoted terms,
including when the stored free bound permits a shortcut. [MzAcross](meta/invert-m-across.proof)
uses that equality twice. The original body predates the fresh local,
and closing has removed it from the inferred type. This supplies
one codomain for every valuation. The final judgments use the
original domain and body in `B` and the returned handle in `G`.

In [MzComputed](meta/invert-m-computed.goal), the body is bound
index zero. [MzTop](meta/invert-m-top.proof) identifies its quotation
as `KTop`. [KzExample](meta/invert-k-example.proof) gives the actual
opening operation in the projection. It returns the local unchanged.
[MzIdentity](meta/invert-m-identity.proof) supplies the recursive
typing judgment under each valuation, using the local's second
field as the domain handle. [MzSkip](meta/invert-m-skip.proof) derives
the closing return directly from the free bound and local ID, with
one unit debited. [MzReturn](meta/invert-m-return.proof) decodes the
stored product. This gives typing and membership for `KLam A KTop`
at `KPi A A` without assuming the two replacement results or an
inference of the body. The domain sort, row and decoder contracts,
heap transition during local inference and successful PI allocation
are still inputs. The theorem does not derive those observations
from a run of the parser and checker.

### Buffered input and command processing

[entryread.mkt](entryread.mkt) projects the two argument observations,
the spelling and length of `cert`, the byte limit, the append and the
call into `run`. [EcBounded](meta/entry.goal) proves that the second
argument is absent, that at most 33,554,432 bytes were read and that
each index below the supplied length agrees with the buffered byte.
[NuSound](meta/reader-entry.goal) transfers the marker positions to the
input. Its syntax and semantic conclusions refer to the matching buffer.
[NoReplay](meta/reader-plain.goal) and [NcReplay](meta/reader-cert.goal)
reconstruct the command-time name tables and request logs. Each
starts with an empty vector. In plain mode a check uses the current
arena. In certificate mode it uses the base saved on entry to the
request section. Each proof produces a single history shared by all
consumers of the logical run. The result for the selected mode
includes [exclusion of an absurd request](meta/reader-consistency.goal).
For a plain log, `PoMap` uses the reconstructed run to justify
transport of the property across every recorded check.

In plain mode [OuMeasured](meta/plain-run.goal) excludes a second
segment and derives the nonzero proof count. In certificate mode
[CeCycle](meta/cert-route.proof) is a single loop. Its three command
branches all use the comparison with the saved check count.
`CeEarlyAsk` excludes queries before the second separator.
`CeLateDef` and `CeLateThm` exclude declarations afterwards.
`CeStep` follows the segment index and transfers the table and arena
across the two skips. `CeFinish` recovers both declaration sections and
the request log, using the nonzero counter tests and the last-segment
guard. [CeProject](meta/cert-route.goal) uses the marker count derived
from the scan to obtain the older `PyRun` interface.

### From the name array to the declaration history

[The finite buffer model](meta/reader-memory.proof) gives a buffer
a total mathematical view by padding unused positions with zero.
Only live positions have to agree with memory. A successful reserve
that copies the live prefix preserves this view even if the allocation
moves. `NwVUpdate` derives the total update law for a push or indexed
write using agreement of the other **live** positions. [NwVBranchOk](meta/reader-block.goal)
and [NwVSmall and NwVJoint](meta/reader-fields.goal) combine these
individual stores and their lengths into the two modeled `add_name`
operations. These lemmas can supply the writes in a trace. They still
require the finite views, store semantics and actual address and word
equations.

[nameread.mkt](nameread.mkt) projects the two branches of `add_name`
from each reader. A new row starts at the old vector length. Reusing a
row writes at offsets from the active count times the width.
[NwSmallStep and NwJointStep](meta/name-ops.goal) turn the ordered writes
into one four-word or three-word update. [Field readback](meta/name-fields.goal)
and [installation](meta/name-install.goal) preserve every earlier active
field. For the small reader the fourth word encodes the theorem flag.
The joint reader uses the graph to check the declaration tag.

[seekread.mkt](seekread.mkt) projects the decreasing lookup loop, the
atom branches and the reads in a check. [NsSmallResult and NsJointResult](meta/name-seek.goal)
show that a hit is the last matching active row. A miss returns the
initial active count. [NrCancel](meta/name-base.goal) gives uniqueness
of the distance computed by the two subtractions. [NrPush and
NrDeclare](meta/name-view.goal) preserve the interpretation of every
query. An older local becomes one binder farther away, and a global
retains its handle. [Balanced calls](meta/name-balance.goal) and
[NpFrame](meta/name-frame.goal) recover the old count and protect the
active prefix while leaving stale rows in place.

[NtLift](meta/name-path.goal) constructs a table, stack, name history
and local context from a modeled path of physical operations.
[NpSound](meta/name-history.goal) proves that the table and the word
array give compatible answers. [The atom theorems](meta/name-observe.goal)
use the same reconstructed context for all queries at that point.
[The declaration theorems](meta/name-report.goal) prove freshness on
a miss and identify the selected entry on a check, even when parsing
the type has changed the vector. Only the small reader yields a theorem
role from the row itself.

[NyStep](meta/name-length.goal) handles every output length satisfying
the vector model. Reserve leaves length unchanged, pushes extend it by
the number of fields and overwrites leave it alone. [NyCapacity and
the two lookup bounds](meta/name-storage.goal) show that a history
starting empty keeps all active fields below the vector length.

[NvPathOk](meta/name-coherent.goal) derives the content and length
histories from one sequence of operations. The guard in the write
trace selects the corresponding [length rule](meta/name-vector.goal).
[Atom lookup](meta/name-combined.goal) now gives the spelling-based
result and the bounds of the selected row together. A check saves an
index, parses a type and reads from the resulting vector. [The selected
row theorems](meta/name-selected.goal) bound the index in both vectors
and recover the entry in the original environment. [NvStable](meta/name-stable.goal)
combines [length growth](meta/name-growth.goal) with [prefix
preservation](meta/name-preserve.goal). Every earlier active field is
in bounds and unchanged, even if the type parse grew the vector.
The input is still a modeled trace. The proofs assume the behavior of
reserve, push and indexed assignment, exact decoding of the relevant
words and the address recurrence for the row width.

### From recursive vector operations to commands

[NeCall](meta/reader-parse.proof) describes the successful calls
of `parse`. It carries the vector, physical length, active count,
global count, cursor, mode, depth and arena. Each variable reference
uses the [lookup loop and selected field reads](meta/reader-atom.proof).
[NeReplay](meta/reader-replay.goal) derives the packed call and its
balanced history together. The [argument loop](meta/reader-loop.goal)
starts each argument with the vector left by the previous argument.
For [both binder forms](meta/reader-binder.goal) the type parse returns
the vector used for insertion. The body receives the incremented
count. The parent gets the body's vector and physical length, including
any inactive rows. [The two reader results](meta/reader-profiles.goal)
recover cursor progress, live handles, decoded syntax, restoration of
the count and preservation of every earlier active field.

[NeTop](meta/reader-top.goal) maintains the same globals and empty
local context across a top-level parse. A [small declaration](meta/reader-small.goal)
or [joint declaration](meta/reader-joint.goal) starts with a lookup
miss and passes the actual returned vector from type to body to
[installation](meta/reader-install.goal). [Requests](meta/reader-request.goal)
use an index saved before parsing the type to read the returned vector.
Only the small reader checks the fourth field. The [joint request](meta/reader-ask.goal)
still needs the graph's declaration tag.

The [three joint sections](meta/reader-run.goal) start with zero
length and active count. [NgSegment](meta/reader-segment.goal)
threads one vector through declarations, requests and the cursor
advance between sections. `NgReplay` reconstructs the `GiRun` used
by [GaSound](meta/arena-sound.goal). No packed name table or balanced
call history is an input to `NgRun`.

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
  separate from the IDs returned by `graph::define`. [JaProject](meta/append.goal)
  derives it from injectivity on the source words in the declaration
  sections. [JgForward](meta/graph-link.goal) and [JgRead](meta/graph-record.goal)
  prove freshness and readback for appended rows under the vector
  layout and word assumptions.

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
concrete refinement must bound the indices used in successful executions.
[ZclRange](#finite-bound-indices) limits the obligation for the selected
recursor. The encoding equations on that interval still need a concrete
implementation proof. The proof makes no claim about the host word size.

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
  [The certificate loop proof](meta/cert-route.goal) derives the
  decomposition into the three phases from command events, the marker
  scan and the projected branch guards. It assumes that the command
  events describe actual parser and checker calls.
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
  from one to the respective exclusive bounds. [graphread.mkt](graphread.mkt)
  reads the fields and tags selected by `graph::define`. The
  `resets` and `groups` modes project the driver loops and the
  three group lengths and stored field order. [ZdnSource](meta/invert-zdn-source.proof)
  checks these definitions with arbitrary consumers.
  [storeread.mkt](storeread.mkt) and [limitread.mkt](limitread.mkt)
  project the vector widths, reads, writes, return index and guards.
  [JfRefine](meta/graph-flat.goal) derives row updates from the six
  name words and 25 declaration words. It assumes an address recurrence
  and a view of the flat vector at each update. [JgForward](meta/graph-link.goal)
  uses the projections, the bounded word inverse and the initial link
  invariant to extend the layout with fresh identifiers.
* [appendread.mkt](appendread.mkt) projects the joint section bounds,
  cursor updates, check flag and exit tests. [JaProject](meta/append.goal)
  constructs the name histories and query log from the nested loop.
  [GfFinal](meta/graph-join.goal) splits the final archive walk at the
  imported declaration count. [GsReplay](meta/graph-joint.goal)
  obtains the intermediate signatures from that same walk.
  [JgRead](meta/graph-record.goal) connects each appended row to the
  command that wrote it, using the local live handles and preservation
  of the term arena through the final state. The resulting
  [GsSound](meta/graph-sound.goal) needs a single final `MaAccepted`.
  It recovers the checks on translated rows without a separate
  per-command signature or tag oracle.
* [GaReplay](meta/arena-sound.goal) supplies the final decoding and
  each `JgPayload` used above. [The atom proofs](meta/arena-atoms.goal)
  establish preservation of prior rows and liveness of the new handle
  from modeled writes. [GaGraphParse](meta/arena-parse.goal) extends
  this to nested terms and the argument loop. [GaFinal](meta/arena-run.goal)
  uses the nonzero check count. The final command must be a request
  ending with a constant node. Its inert key gives reachability after
  that allocation. [GiPass](meta/arena-pass.goal) works backwards from
  there, using the input reachability of each allocation and composing
  the preserved prefixes. This removes the per-command payload premise
  and the separate final decoder premise from [JaSound](meta/append.goal).
  The underlying node relations still require reachability at entry,
  the memory and word layout laws and decoding after a successful write.
* [reflect.mkt](reflect.mkt) reads each `check` body, including the
  two different argument orders for equality. It also locates the APP,
  LET, PI and LAM arms in `synth` and `infer`. It emits [definitions](meta/guards.proof)
  in [stateful return semantics](meta/flow.proof) and [projected call
  semantics](meta/paths.proof). The latter assume the handles have
  been decoded and omit allocations and failing paths. Replay uses the
  fresh output. Tests change operands and guards and bypass the copy
  comparison to require a proof failure.
* The archive `infer`, `hcache` and `fall` modes read the cache
  tests and assignments, the default dispatch and the node fields.
  [ZdaOpen](meta/invert-zda-open.goal) checks the projected default
  path against explicit tests and a heap update. The [operand
  call proof](meta/invert-zdb-induct.goal) uses the order recovered
  from a projected zero return by [ZdcOrder](meta/invert-zdc-order.goal)
  in [ZdcStore](meta/invert-zdc-store.goal).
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
* [generation.mkt](generation.mkt) extracts the slot fill, initial
  counter and increment. The [reset proofs](#bounding-stamps-across-archive-resets)
  require a finite history of these updates and a word range.
* [rows.mkt](rows.mkt) extracts the key comparisons and stored fields
  from both interners. Its `publish` mode extracts the archive bucket
  reads, traversal link and ordered stores for a given position.
  [The row proofs](meta/rows.goal) check hits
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
  archive integer fast paths and [zero returns](meta/invert-zdc-zero.goal).
  [The numeric bounds and dispatch](meta/evaluate.goal)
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

1. Construct `HkMain` with the [HzSound callback](meta/invert-h-sound.goal),
   `NgRun` and `MaAccepted` from
   successful executions. Connect the C projections to execution under
   the stated host contracts. Derive `DgScan`, `DgLoop`, `DdCycle`,
   `IaInit` and `HzCall`, including vector writes, allocation,
   arithmetic, the parser and synthesis logs, the projected `sort_of`
   execution and `HzReady` at each call. Construct the `NzSound` and
   `MzSound` call trees and heap premises. Establish `ZadArm` on a
   LAM miss and `ZalArm` on a PI miss. Preserve the history in
   recursive synthesis and head calls for the remaining branches.
   Derive the `NeCall` and `ZbcBatch` premises of `ZbdFirst` from the
   reader, heap operations and rule writes. Include the literal
   cursor and empty-binder checks. Derive the two reader calls,
   sort read and representation laws of `ZbeFirst` from execution.
   Derive the successful operations of `ZbfFirst` and its sealed
   key law. Derive the projected operations in `ZbmFirst` from
   the same execution, including dispatch in the production checker.
   Derive the remaining representation and code equations in
   `ZbsChecked`, including the dictionary and agreement of the
   stored name with the source. For `ZceBody` derive the command
   trace and reach the tag test from the production reader.
   For `ZcnBody` establish the tree selector, finite index and uniform
   decoder equations. Derive the syntax predicate and dependency
   projections for each format. Connect the archive comparison
   word to the distinguished tag in `ZcnSchema`. Establish
   `ZcoCodes` and the representation equations of `ZcrImage`.
   Derive `ZcsHistory` and the `ZctRun` projection from execution.
   Establish the nested interval and branch evidence together,
   including the inferred types, comparisons under binders and
   record projections. The status invariant and `MmReach` then
   follow by `ZcsReach` under the indicated premises.
   For the body and joint proofs, derive the initialization and
   intervals in `ZcuRun` as well as the inference witness in
   `ZcuCall`. Connect the per-row checks to the same execution
   of the graph walk, including the sort and boundary checks.
   For `ZcwAction`, derive the guards, child calls, decoding and
   physical operations from execution. For applications, establish
   `ZdbTree` for the head step, the opening of the body and
   the candidate's liveness. For `ZddSound`, derive the application
   and lambda decoder laws, the rebuild and the opening relation.
   Derive `ZdhEarlier` from the earlier application check and head
   reduction. Derive the selected bucket, `ZdmTrace` and `ZdkIntern`
   from the same execution as the cache history. Derive the
   declaration vector range, the imported `ZdoEmit` history and the
   `ZdoRun` block pass from the parser and checker. Relate all four
   block columns to the actual vector and justify the arithmetic
   for the family lookup. Match each qualification choice to
   the execution that updates the generation. Establish that raw
   slot loads and link traversal use the selected addresses.
   Extend the argument
   to inference misses and fresh comparisons.
   For `ZdiJoint`, derive the body inference and comparison witnesses
   in `ZdiCall` from the same run as the preceding sort check.
   Derive the update paths for `ZdgLater` from nested calls
   and establish the cache invariant across generation changes.
   For the early opening paths, derive `ZdeRows` from the arena
   history. Prove preservation of the loose bound and meaning of
   cached openings. Handle recursive substitution and rebuilding
   under binders, lets and projections.
   Account for early constant returns,
   operand selection and the guards for fast evaluation, numeric
   reductions, unfolding, iota, quotient and field selection.
   Derive the represented poststate and decoding laws for the
   product store. Prove the remaining arms including projection,
   and connect the returned word to the caller.
   Prove that the operational guard projection matches
   the generated comparisons and control flow.
   Derive the `ZccSite` observations for each selected
   application from execution. In the two wrapped examples,
   identify the argument with the inferred handle and read the
   lambda domain fields. Generalize to arbitrary well-typed
   arguments. Establish the `ZbwNames` and `BsTags` equations.
   Extend conversion beyond equal handles
   and equal head results. Establish the corresponding
   histories at later declarations and queries.
   Prove the physical tag law `ZbjTags` and carry the recursive
   cache argument across declarations and requests.
   Handle multiple declarations and connect the request sequence to
   the loop counters and end of input. Establish the semantic validity
   of prior cache entries.
   For the broader recursive synthesis theorem, construct the root
   and child marks, the `ZavFields` and `ZaxData` facts,
   the `ZanAtoms` decoding law at each sort read and both root quotations.
   Extend `ZamLayer` to other reductions and general beta arguments.
   Extend the `ZbmLayer` heap result beyond registration and the first
   synthesis to declaration bodies and the remaining comparison paths.
   Extend the `ZalStep` typing argument to all
   of these paths.
   Derive the cached
   source bound and address stability from the arena history. Derive
   `NzDemand` for each reached beta redex. Cover the remaining non-lambda APP paths,
   including longer spines, successor, projections and recursors.
   Extend `YzEquality` to distinct opened handles under PI and LAM binders.
   Derive `ZoInit` from the executed reserves and loops and a `ZkReach`
   derivation for each production input to synthesis. Prove the frame and memory
   separation on these heaps, the syntax of constructor keys, argument
   validity and older dependencies of each node. Prove liveness at both
   memo writes, the frame for the empty auxiliary flag and
   preservation of the decoded view and trees on counter writes.
   Derive the commands of `ZvPhysical`, including the loop, reserve,
   metadata and pushes, from the same execution. Prove the allocator
   observations, live frame, decoder locality and allocation schedule
   used in `ZvHistory`. Transport the recursive synthesis calls and
   their results to the logical heaps used in `ZtSound`.
   Relate the maximum bucket head to this run's allocation history
   at every publication. Establish the word and sentinel interpretation
   from the generated operations. Prove
   counter isolation, key shape,
   the LOCAL leaf and tag laws, syntax stability, and `YzRight`,
   `LzFree` and `MzRead` from the representation.
   Derive APP syntax
   and tag separation from the arena representation. Extend the
   synthesis induction to misses outside APP and connect its call
   tree to execution.
   Establish the joint input buffer and sort setup. Connect
   `IcBefore` and `IcLater`
   to the executed vector and syntax arena reads. Derive the projected
   `CpSynth` execution from the production C for the covered branches
   and extend coverage to the recursive arms. Establish `DzArena`,
   `DzBounds`, `FbBase`, `CxPick`, `DzSplit` and disjoint allocations
   from concrete storage and arithmetic. Prove that
   both early reads see the same vector and that earlier calls
   preserve the cache invariant on reused handles. Derive the
   `NeCall` trees and `NsSmallFind` and `NsJointFind` observations
   from executed instructions. Construct the finite buffer views and
   justify the live-cell copying, assignment, length and capacity
   premises of the store proofs. Derive the decoder equations, word
   bounds, initialized arena, fresh identifiers and concrete cache
   updates and resets.
   In particular, derive the flat graph views, initial links, bounded
   word inverse and allocation premises of `PnGraph` and the external
   constant reader. Relate the graph name pool and imported universe
   tables to the joint reader. Prove `JaCode` for the source words
   and the concrete encoding.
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
its type checking, beta conversion, cache keys and invalidation on
temporary term reuse, the mathematical encodings and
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
