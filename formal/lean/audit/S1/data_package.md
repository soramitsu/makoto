# S1 package replay on Windows sources

[DataPackage](DataPackage.lean) checks a finite table of certificates against
a canonical Core file. It decodes the program, checks the calls with
`handed`, computes the levels of the call graph, generates the obligations of
every function with a body and consumes exactly one proof per obligation in
order. A function without a body has an empty row. A function that fails
generation rejects the package even if its body has no obligations in Ukehi.

`Package.correct` proves that a successful result uniquely identifies the
program represented by the input bytes. For each body and every admissible
input meeting its preconditions, a run on the Lean call machine either
returns with the postconditions and the machine guarantees or exhausts a
resource budget. If the function must terminate, there exist sufficient
depth and step budgets for all runs with enough evaluation fuel. The result
quantifies over the interpretation of specification functions. For
console reads the theorem quantifies over every stream of completed
responses, including end of file. Each read consumes one response.
Hardware faults and blocking are outside that model. See
[the model](data_goal.md) for the supported constructs and assumptions.

The `Replay` structure requires a proof of validity for each accepted
obligation. [Mixed replay](DataPackageBounds.lean) supports direct and
selected interval certificates. [Raw file replay](DataPackageFiles.lean)
chooses the ordered interval checker for `bounds` and the arithmetic checker
for `direct`. Direct replay uses a stop hint based on candidate weights.
The hint only chooses a prefix.
The ordinary checker must accept the weights of every resulting matrix.
`filesEq` proves the interpreter's iterative byte packing gives the same
decision. The identity comparison with a release is separate.

## Using lemma calls

The [generator](DataGoalGen.lean) checks actuals in the caller, builds
the lemma's parameter environment and emits the preconditions. A call
also generates one `lemmaLaw` obligation per conclusion. Each uses the
facts from **before** the call. No conclusion can establish itself or
another conclusion from the same call. A missing body, bad parameter
index, repeated parameter or wrong argument count stops generation.
[Snapshots](DataGhostSound.lean) bind an immutable logical copy of a
slice. The runtime slot stays unavailable to moves and copies.

[Defined.verifyAt](DataPackageLaws.lean) checks the production receipt
row in order and checks every additional law through a separate proved
derivation. Its conclusion includes existence of a meaning satisfying
the checked specification definitions and correctness for every such
meaning. The [derivations](DataLawRoutes.lean) include the mask involution,
the byte round trip, the [ledger sum](data_lemma_sum.md) and three
[Norito writer laws](data_lemma_digits.md). The interpretation check
supports acyclic definitions in the given order, the singleton
recursive ledger sum, [guarded countdowns](DataCountdown.lean)
and the [workspace model](DataWorkspaceModel.lean).
The latter takes `total(-1) = 0` to extend the recurrence outside its
declared domain. Its proof covers every argument list and makes no
uniqueness claim. The local writer model does not establish a
meaning for all 86 Norito definitions. A successful comparison of
writer laws alone cannot admit that package.

## Ranked specification equations

[Ranked.verifyAt](DataRankedPackage.lean) uses the same receipt and
law tables with a different interpretation check. Assign each
specification function a level and a local number for the decreasing
argument. Calls to lower levels need no decrease. The scanner checks
each argument separately for nested calls. A call within the same
level must decrease the
[rank](DataRankedMeasure.lean) of the selected argument. The
[call check](DataRankedCalls.lean) finds it in the callee's parameter list.

The rank of an integer is its nonnegative part. The rank of a sequence
is its length. For arbitrary images the proof uses the maximum of both.
Subtracting a positive literal from the integer or length decreases
a positive rank. Dividing the integer or length by a literal greater
than one also decreases it. A slice can drop a positive number of elements
at the front or put its upper endpoint strictly below the old length.
The proof includes endpoints clipped to the available sequence.
[A named value](DataRankedBinding.lean) can supply the decreasing
argument or the upper endpoint of a slice. The check remembers a
strict bound only where positivity already holds. Each new binding
replaces the fact for its name. Pattern arms and quantifiers discard
all saved facts before checking their bodies. The [controls](DataRankedBindingCases.lean)
cover reuse, nested bindings, shadowing and invalid endpoints.

The [guard check](DataRankedGuard.lean) establishes positivity by an
integer comparison or a sequence length test against zero. Either arm
of a conditional can establish this fact. The [scanner](DataRankedScan.lean)
tracks the fact through nested conditionals. The [traversal](DataRankedVisit.lean)
checks call arguments, machine operations, aggregates, local bindings,
pattern arms, quantifier bodies and binder ranges. A binder changes
the logical environment but keeps the selected parameter. At entry
the current and old parameter values coincide. [Controls](DataRankedNested.lean)
reject non-decreasing calls hidden inside a helper argument, a binder
range or a quantified body, and an unsupported result placeholder.

[Existence and uniqueness](DataRankedMeaning.lean)
use the level first and the argument rank second.
The equations hold at every declared function for every
argument list, including calls outside the precondition. This proof
covers specification recursion. Calls between executable functions
still require the ordinary layering check.

Run the audit from the repository root with the same tools as the
package replay. Omit `--checked DIR` for a fresh proof of all prerequisites.

```sh
work=$(mktemp -d)
bash formal/lean/audit/S1/ranked.sh --work "$work/ranked" --jobs 2
```

The [controls](DataRankedCases.lean) check two mutually recursive
Boolean equations with different argument positions and a second group
that removes elements from opposite ends of a sequence. They refuse a
reversed guard, zero and negative decrements, an unknown target, the
wrong parameter, an invalid level assignment and five changes to
the sequence guard and the slice endpoints. This is a check of
the equations. Rust acceptance of those declarations is outside its scope.

### Workspace at negative indices

[The recurrence theorem](DataRankedChain.lean) handles equations on
integer indices with a base at zero. At negative indices the state
must be unchanged and the recursive step must have a right inverse
that preserves admissible values. A choice at minus one and the
inverse then determine a solution below zero. All solutions agree
at nonnegative indices by induction from the base.

[Workspace](DataRankedWorkspace.lean) checks equality to zero.
The recursive clause still applies to negative indices. The
[extension proof](DataRankedExtension.lean) uses the existing source
shape check and permits a separate byte at minus one for every
sequence. The choices zero and one give distinct meanings there.
Nonetheless every pair of meanings agrees on the total for each
sequence and nonnegative index.

[Combined.verifyAt](DataRankedCombined.lean) admits either
interpretation check and proves package correctness under every
meaning satisfying the equations. The theorem restricts agreement
for the Workspace total to sequence arguments and nonnegative
integer indices. The two routes are disjoint. A well-founded
interpretation of the entire Workspace table would contradict
the two solutions at minus one.

### Extending an interpretation

[Prefix.verifyAt](DataRankedPrefixPackage.lean) checks the first
`n` definitions separately. Their bodies may call only one another,
and taking the prefix must preserve the slice limit. The [extension
proof](DataRankedExtend.lean) supplies values for any later groups
that pass the rank check. [Restriction](DataRankedPrefix.lean)
recovers a prefix interpretation from any solution for the whole
program. Agreement on the prefix implies agreement on all declared
functions. The executable checks and generated goals still cover
the whole program.

For a Workspace prefix, [every solution](DataRankedSeeds.lean)
corresponds to a choice of one byte per sequence at minus one.
[All choices extend](DataRankedFreedom.lean). Two full solutions
agree on every declared function exactly when the choices coincide
for every sequence. Later equations may depend on the chosen bytes.

### Solving a subset of the equations

[Residual.verifyAt](DataRankedResidual.lean) permits unsolved
equations anywhere in the table. It checks that every body uses
supported forms and calls declared functions. It then checks descent
for every equation outside the unsolved set. The declaration numbers,
arguments and slice limit stay unchanged.

Given arbitrary answers on the unsolved set, [completion](DataRankedExtend.lean)
supplies the unique values and truth judgments satisfying all the
other equations. A full model exists exactly when some completion also
satisfies the unsolved equations. Evaluate those bodies with the
completed interpretation because they can call the solved functions.
The package implication still requires a solution to those remaining
equations, the call and layering checks and verified goals.

If the solved functions call only one another, [independence](DataRankedIndependent.lean)
gives existence and uniqueness on the selected declarations alone.
This conclusion requires no interpretation of the rest. The
[controls](DataRankedResidualCases.lean) place a cycle between two
definitions and include a guarded quotient. The first definition is
independent, the last depends on the cycle. Eight altered checks fail.

The [library inventory](DataRankedLibraries.lean) tries each parameter
as a decreasing argument and orders the definitions that pass. It
checks both the final assignment and the independent subset. The
[byte reader](DataRankedBytes.lean) packs halves separately for large
inputs and agrees with `decodeAt` for every split depth and fuel.

### Digit equations at arbitrary integer widths

An equality test against zero does not imply that the recursive
branch has a positive width. [The digit rule](DataRankedDigits.lean)
uses the distance from the offset to the end of the sequence. That
distance eventually vanishes, even for a negative initial offset.
Beyond the end, each indexed digit is zero. Choosing zero there
gives a solution even when the width never reaches zero.

For [uniqueness](DataRankedRadix.lean), consider two solutions with
different answers at one argument. The difference equals the radix
times the difference at the next argument. Since the absolute radix
exceeds one, the next difference must be nonzero and strictly smaller
in absolute value. Iterating this would contradict descent on natural
numbers. The argument applies to arbitrary lists of images, including
missing parameters and noninteger width arguments.

[The recognizer](DataRankedDigitRead.lean) checks the actual recursive
target, offset, width, digit read, optional remainder and literal
multiplier. [The interpretation](DataRankedFoundation.lean) is forced
by those equations. [Completion](DataRankedCompletion.lean) solves
other ranked functions using these answers and the proposed remaining
values. [The package check](DataRankedClosed.lean) still needs a
solution of the remaining equations. The [controls](DataRankedDigitCases.lean)
solve two digit definitions and an intervening caller with no remaining
equations. They reject eight changes, including a conflicting assignment
on a recognized function.

### Integer recurrences with finitely many possible results

An equation at a negative index can depend on an answer at a still
smaller index. At each index, [the proof](DataRankedFinite.lean)
keeps the answers admitting arbitrarily long continuations. These
sets are nonempty because the step has finite range and every finite
chain can be evaluated from its end. The proof chooses each successor
within the next set. It requires no inverse for a step.

[Forward substitution](DataRankedFiniteIndex.lean) supplies the
nonnegative answers. [The argument proof](DataRankedCursor.lean)
preserves the other arguments at recursive calls and checks the
original equation on every list of images. [Machine bounds](DataRankedMachine.lean)
establish finite ranges without enumerating any machine words in
the executable recognizer. The checks for [a U64 bitwise OR](DataRankedFrame.lean)
and [a conditional U16 result](DataRankedLiteral.lean) inspect the
recursive arguments, bindings and absence of other calls.

[The model](DataRankedFiniteRows.lean) supplies one interpretation
of every recognized row. All solutions agree on calls with a
nonnegative integer index and the specified argument list.
[Completion](DataRankedFiniteFill.lean) extends the chosen solutions
by the digit and ranked equations. A full model exists exactly when
some choice of solutions and remaining values also satisfies the
remaining equations in that completion. [The package check](DataRankedFinitePackage.lean)
requires every equation covered. [Two equations](DataRankedFiniteCases.lean)
passed and eight changes failed.

### Product and conjunction countdowns

For a product, zero is unchanged by multiplication with any integer.
For a conjunction, false is unchanged by conjunction with either truth
value. [These fixed answers](DataRankedAbsorb.lean) give solutions
at negative indices even if the other arguments change at each call.
The [recognizer](DataRankedAbsorbRead.lean) checks the parameter lookup
on the recursive call, the unit decrement, the test at zero and
the absence of further calls. [The argument](DataRankedAbsorbEquation.lean)
handles truth judgments and ordinary values separately. All solutions
agree at nonnegative integer indices.

[The interpretation](DataRankedAbsorbModel.lean) covers all recognized
rows simultaneously. [The package check](DataRankedAbsorbFill.lean)
then covers the remaining finite, digit and ranked functions.
Two [countdowns](DataRankedAbsorbCases.lean) with different parameter
positions passed. Eight changes to targets, arguments, nested calls or
the remaining set failed.

### Recursion over integer intervals

If the last two arguments are equal, the equation returns its
initial value. Otherwise the last argument decreases, even if it
is already smaller than the preceding argument. A [trajectory](DataRankedTrajectory.lean)
through the finite results of a step supplies answers at every
integer. To evaluate zero, apply the original step to the chosen
answer at minus one. The test for equality stays in the step.

The [helper check](DataRankedHelper.lean) accepts a closed U64
bitwise XOR and its callers returning a U64 complement. The proof
bounds both helper layers on all arguments. The [interval reader](DataRankedInterval.lean)
and [equation proof](DataRankedIntervalEquation.lean) check the
original arguments in each recursive call and the helper application.
[The model](DataRankedIntervalModel.lean) solves both arities. On
ordered integer endpoints [every interpretation agrees](DataRankedIntervalAgreement.lean)
by induction on the difference.

[Composition](DataRankedSupply.lean) supplies this model before
solving the previous families. [Interval.verifyAt](DataRankedIntervalFill.lean)
requires the entire definition table covered. A [four-row table](DataRankedIntervalCases.lean)
passed, including both helper layers and both arities. Eight changes failed.

### Forward movement and positive predicates

The [forward recurrence](DataRankedPadded.lean) increments an
integer position. Negate that position to use the integer trajectory
theorem. A closed initial expression and the outer U64 OR give a
finite range at each step. [Its model](DataRankedPaddedModel.lean)
covers arbitrary arguments.

[Check each call](DataRankedPositive.lean) in a group of Boolean
equations. Tests, let initializers and actual arguments must depend
only on earlier rows. Recursive predicates may occur in conjunctions,
disjunctions and branches. The [least fixed point](DataRankedLeast.lean)
gives the least simultaneous truth assignment for fixed earlier
answers. [Evaluating the original bodies](DataRankedBooleanModel.lean)
with that assignment supplies the images as well as their truth values.

[Composition](DataRankedBooleanFill.lean) first interprets earlier
rows, then the predicates, then ranked callers. With a [closed
prefix and unchanged layout](DataRankedBooleanPrefix.lean), every
model of that prefix extends to a full model with the same prefix
answers, and every full model restricts to the prefix. The
[controls](DataRankedBooleanCases.lean) check a forward recurrence
and two predicates with a base and later caller. Five changes to the
recurrence and nine changes to predicate uses or scheduling failed.

### Array updates and sequential declarations

A descending position with an equality test may never reach its
[stopping point](DataRankedCountdown.lean). A write to an empty
array always leaves it empty. Use that array on the unbounded tail,
then follow the original equation on every other argument. The
[argument check](DataRankedPosition.lean) recognizes calls with
two, three or four arguments. It also keeps an exact test for
image equality when two arguments have the same numeric projection.

[Follow writes](DataRankedWrite.lean) through intermediate lets.
Rebinding a name removes the old fact about it. [The original
equation](DataRankedArray.lean) holds for every input. Given earlier
answers, all solutions agree on integer positions at or above the
integer limit.

[Sequential composition](DataRankedSequential.lean) interprets earlier
declarations before the later ones that call them, retaining all
answers at skipped rows. The [combined check](DataRankedSequentialFill.lean)
requires complete coverage to supply a full model. The [three-row
control](DataRankedSequentialCases.lean) exercised direct writes,
chained writes and both kinds of stopping point. Nine changes failed.

### Fixed-length vectors and records

A [finite invariant](DataRankedInvariant.lean) on the negative
tail suffices. At each negative step the original operation maps
the preceding set into the current one. Pick a trajectory through
the nonempty finite sets. The result follows the original body at
every index, including malformed arguments and nonnegative positions.

[Fixed-length vectors](DataRankedVectors.lean) of machine words and
the out-of-bounds defaults form a finite set. [Track reads](DataRankedVectorRead.lean)
from a previous vector and wrapped sums through let bindings. The
[iteration proof](DataRankedIteration.lean) uses the actual call
arguments to establish the [vector model](DataRankedVectorModel.lean).
The [record layouts](DataRankedRecord.lean) keep fields from the
original argument, the vector and an empty scratch array. The
[step](DataRankedRecordBody.lean) either retains the vector or calls
an earlier helper. The checked helper body returns a vector in
the same finite set at every argument. Its defining equation
[supplies this fact](DataRankedRecordModel.lean) to the record step.

[Interpret the prefix in order](DataRankedOrdered.lean), preserving
earlier equations through each extension. A complete check supplies
a model without any prescribed answers. The [package implication](DataRankedOrderedPackage.lean)
still requires the call, layering and generated proof checks.
The [four-row control](DataRankedOrderedCases.lean) covers the
helper, vector recurrence and both record layouts. Nine changes failed.

## Results

| Check | What the result establishes |
| --- | --- |
| [Steps](DataPackageCases.lean) | The released ten certificates for `twice` suffice for the two-body package under the existing `Released` premise. Missing or extra rows, missing or spurious evidence and invalid Core are refused. |
| [Octet](OctetComplete.lean) | The kernel proves package acceptance and correctness from the canonical x86-64 Windows Core. The public boundary function maps 255 to 0 and 256 to 77. The reader is checked for every modeled stream. |
| [Escape](EscapeComplete.lean) | The kernel decodes the 6,890 Windows Core bytes and proves the single function postcondition directly from the exact XOR assignment equation. The entry has an empty row and still passes every function check. |
| [Reader examples](ReaderExamples.lean) | Both reader programs satisfy the executable theorem and every scalar example. Reversing each example's sign fails the check. |
| [Transfer](DataPackageFilesVM.lean) | The evaluator accepted the x86-64 Windows Core, five bodies, 20 function certificates and eight example questions. The [kernel replay](transfer_kernel.sh) constructs a separate proof for this concrete program. |

The octet proof decodes 8,198 bytes of [Core](OctetData.lean), regenerates
[both questions](OctetAsked.lean) including all hypotheses, checks the
[two original files](OctetEvidence.lean) and verifies all six
[matrices](OctetMatrices.lean). The second question uses two split stops
and a row test to reproduce the producer's prefixes. The theorem needs no
assumption about the files or the producer. [OctetReader](OctetReader.lean)
regenerates three additional function obligations. Two call preconditions
follow by reflexivity in a disjunction. The checked addition uses the
byte's range and the failed equality test against 255. These are direct
[Lean proofs](DataGuarded.lean), independent of the reader's receipt
files. Each row specifies its proof route. A rejected receipt cannot
fall back to one of these rules.

[Scalar.verifyAt](DataScalarExamples.lean) then reads all examples from the
same decoded program. It checks argument and result ranges, preconditions
and the declared polarity of each outcome. The proof relates both the
logical value and truth of every successful evaluation to the existing
term semantics. Unsupported expressions fail even under negation. This
route requires empty lemma and specification function lists. The
[extended example comparison](DataExampleTranscript.lean) separately
checks question generation for refinements and definedness conditions.
It grants no additional proof route.

The combined theorems cover all eleven questions of `octet` and all five
of `escape`. [EscapeExamples](EscapeExamples.lean) also identifies the
two exact outcomes, refutes six changes and checks missing results.

The transfer observer checks the Core digest, certificate digests, base,
goal identities and proof status against the supplied Ofuda. It sends one
row per function to Lean, including the five empty builtin rows. Four
controls remove, duplicate or damage a certificate or append a byte to
Core. Four more reverse individual example signs. The observer checks
the eight example receipt identities. Lean proves these claims by
evaluation of the regenerated terms. These results use rules v1.

## Reproduce

Run from the repository root with Lean 4.30.0 and `leanchecker`.
Allow 7 GB per parallel Lean process and up to 15 GB each for
`DataCertCalls`, `DataCertMoves` and the transfer reductions. The
[package driver](../../../native/s1_package/README.md) prepares the
module order, compares the replay sources and records each transcript.
The [service planner](real_goals.md#shared-service-replay-driver)
checks the packed literals, Transfer row order and receipt identities.
Use current `kamotsu` and `makotoc` with `jq`, `shasum`, `zip` and `unzip`.
The independent controls run without the original Windows archives.
The package proof driver and transfer kernel driver use the same Makoto
checks when supplied with those archives.

```sh
audit=formal/lean/audit/S1
sh "$audit/service/check-package.sh"
sh "$audit/data_package.sh" --work /tmp/s1-package --jobs 2
```

For a comparison to the original octet bundle and a fresh transfer replay
supply the two Windows qualification zips and the canonical Core emitted
for transfer. The Core file contains no trailing newline. Each work
directory must be new.

```sh
sh "$audit/data_package.sh" --work /tmp/s1-windows --jobs 2 \
  --octet "$REVIEWED/octet.zip" --transfer "$REVIEWED/transfer.zip" \
  --core "$CORES/transfer.json" --escape /tmp/s1-windows-comparison/inputs/escape.json
sh "$audit/transfer_kernel.sh" --checked /tmp/s1-windows --work /tmp/s1-transfer \
  --transfer "$REVIEWED/transfer.zip" --core "$CORES/transfer.json" --jobs 2
```

The transfer driver uses the trusted object directory from the previous
run and checks its source dependencies. Its [probe](TransferProbe.lean)
proposes matrices and groups repeated calls. Each generated proof must
establish the exact regenerated questions, serialized evidence and
checker results using [TransferKernel](TransferKernel.lean). The 20
receipts yield 33 branches with 26 distinct nonzero checker calls.
The final module is `TransferComplete.lean` in the new work directory.
Allow up to 15 GB per parallel process for this step.

For `--escape`, use the canonical Core from the
[Windows reader comparison](real_goals.md), here shown with its work
directory set to `/tmp/s1-windows-comparison`. The octet comparison
expects the exact archived compiler base and files.
A different build can give a different base even for identical source.
The general theorem and the embedded octet proof can be checked without
an archive. These comparisons do not authenticate reviews, inspect a PE,
prove the behavior of console writes, or change any Ofuda stage.
[The real program comparison](real_goals.md) measures agreement with
Ukehi independently of certificate replay.
