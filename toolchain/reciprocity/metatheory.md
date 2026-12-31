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
execution. An APP miss is outside this projection.
[CyHit](meta/invert-c-hit.goal) handles a nonempty
cache on any live syntax row with the cache invariant.
Both readers reconstruct name tables from traces of writes and
lookups in a flat vector. The joint proof relates the translator's
vector writes to one walk of the final declaration graph. The missing
implication is from successful production execution on the original
bytes to traces satisfying the representation and checking assumptions.

## Replay

From the repository root, with the system C11 compiler available, run

```sh
PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh metatheory
SANITIZE=1 PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh metatheory
PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh dependent
```

[The driver](../../examples/learn-reciprocity/check.sh) uses a Makoto
seed or builds one from the pinned snapshot. [The tests](../../examples/learn-reciprocity/meta-test.sh)
translate selected source and the generated `dependent.c`, combine the
derivations in dependency order and supply a separate sequence of
required conclusions. The driver uses the same translation unit for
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
each checked 3,145 theorems and 1,955 required conclusions on identical
inputs. Each extension replayed all the derivations and goals.
The independent checker was rebuilt at the instruction projection
stage to reduce the cost of term lookup.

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

The driver has 1,626 refusal cases. The table counts each case once.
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
The driver checks the snapshot when there is no existing seed executable.
The digest identifies the bootstrap input. The HOL checker still reads
and verifies every derivation.

The separate [dependent tests](../../examples/learn-reciprocity/kernel-test.sh)
accepted the closed identity twice in one request section and rejected
68 invalid certificates. The plain-mode tests accepted a theorem with
no requests and an interleaved stream with three checks. They rejected
six invalid streams, including a forward reference and an alias of a
sealed handle registered as a definition.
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
[nodestore.mkt](nodestore.mkt) matches the generated `node` body,
the field accessors, reservation and push helpers. It projects the
three comparisons and eight pushed operands into `ErGate` and `ErStore`.
The other operations in the body are checked syntactically.
[headread.mkt](headread.mkt) checks the generated guard, memo test
and reload, field reads, dispatch, bounds tests, direct store and
return of `head`, along with `sort_of` and the relevant helpers.
[HzCode](meta/invert-h-code.goal) connects the ten default operands
to the commands used in the proofs. The same reader checks the LET
arm, `open_body` and the opening path through `replace`. Its `let`
and `replace` modes emit eight and thirteen more operands respectively.
The APP arm and the closing path remain opaque.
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
Deriving these facts for each live arena and connecting the two
call trees to production execution remain open.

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
  reads the fields and tags selected by `graph::define`.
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

1. Construct `HkMain` with the [HzSound callback](meta/invert-h-sound.goal),
   `NgRun` and `MaAccepted` from
   successful executions. Connect the C projections to execution under
   the stated host contracts. Derive `DgScan`, `DgLoop`, `DdCycle`,
   `IaInit` and `HzCall`, including vector writes, allocation,
   arithmetic, the parser and synthesis logs, the projected `sort_of`
   execution and `HzReady` at each call. Construct the `KzSound`
   call trees and heap premises, cover APP misses and closing,
   and establish the joint input buffer and sort setup. Connect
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
