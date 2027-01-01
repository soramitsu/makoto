# Valid obligations make a program correct

The [data semantics](data_full.md) says what a program does, and the
[static checker](data_static.md) shows that an accepted program never becomes
ill-formed. This packet adds the obligations. It defines in Lean a copy of the
generator of verification conditions in Ukehi, gives the generated formulas a
meaning, and proves what valid obligations establish: a run returns with the
postconditions, or stops because a limit on it was reached. No other fault
occurs. If the termination obligations are valid too, a function that may not
diverge returns when the limits are large enough.

The fragment covers scalars, structs, arrays, `Option`, enums and boxes, with
`If`, `Switch`, `While`, `Break`, `Continue`, bounds and variant checks,
assignment through paths, assertions, contracts with quantifiers, `match` and
calls of specification functions, and calls with values, shared references and
exclusive references, also recursive ones. A parameter may be a slice. The
stack machine also handles five console output operations, `read_byte` and
[call-scoped byte workspaces](scratch.md).

The definitions of values, places and the static checker are shared with the
packets on [calls](data_call.md), [loans](data_loan.md), [slices](data_slice.md)
and [vectors](data_vec.md). This adds nothing to the theorems here. `goals`
answers `none` for a function that uses such a form. The first four theorems
below also need `accepts p = true`, and a call in any function refutes it. The
theorems of [DataGoalAlone](DataGoalAlone.lean) check only the function that
runs, so other functions of the program may use every form of those packets. The
theorems of [DataGoalStack](DataGoalStack.lean) and
[DataGoalReturn](DataGoalReturn.lean) are about programs whose functions call
each other.

## The theorems

`goals : Program → Func → Option (List Obligation)` in
[DataGoalGen](DataGoalGen.lean) is the generator. It answers `none` for
everything outside its fragment. An `Obligation` has binders with their types,
hypotheses, a claim, a class and a site. `Obligation.Valid p g` says that the
claim holds under every choice of values of the binder types that makes the
hypotheses true. Integer binders range over all integers, as in Ukehi. The
width of a machine integer, the length of an array and the conditions of
components are hypotheses, which [DataGoalShape](DataGoalShape.lean) defines
like `wf` in Ukehi. [DataGoalPrelude](DataGoalPrelude.lean) proves that powers
of two, bitwise operations, `toBool`, `Seq.len`, `Seq.get`, `Seq.update` and
`Seq.subrange` mean what the prelude defines, that `Makoto.V2.list_set` is
`Seq.update`, and that `List.replicate`, `Option.isSome` and `Option.getD` are
those of Lean. The arithmetic operators are those of Lean.

The statements are in [DataGoalSound](DataGoalSound.lean). They share these
premises:

* `accepts p = true` from the static checker, for the whole program. A call in
  any function makes it refuse the program;
* `p.fns[fid]? = some f` and `f.body = some code`;
* `goals p f = some gs`;
* `Admissible p f args`: the arguments match the parameters in number and type,
  are complete and hold distinct boxes;
* `Requires p f args`: every `requires` clause is true of the arguments, and no
  slice is longer than the limit in [Programs with calls](#programs-with-calls).

| Theorem | Further premises | Conclusion |
| --- | --- | --- |
| `safe` | every `g ∈ gs` outside the class `termination` is valid | `enter p fid args b n` succeeds with a value that satisfies `Promises p f args`, or is rejected with `limit`. This holds for every budget `b` and fuel `n`. |
| `faultless` | the same, a start `Begins`, and a store that is `Live` from it and `Fails` with `why` | `why = limit`, and the step budget is spent at that store. So `bounds`, `overflow`, `divZero`, `shift`, `variant`, `unreachable` and `invalid` cannot occur. |
| `fromBytes` | the same as `safe`, and `decode bytes = some p` | `entry bytes fid args b n` succeeds with `Promises` and the `Ensures` of [DataFullRun](DataFullRun.lean), or is rejected with `limit`. |
| `total` | `decode bytes = some p`, every `g ∈ gs` is valid, `f.mayDiverge = false` | There is a number `steps`, chosen before the budget, such that every run with nonzero depth, at least `steps` steps and fuel above its rank succeeds with `Promises` and `Ensures`. |

`limit` means that something ran out: the stack depth or the steps of the budget
`b`, or the fuel `n` of the evaluator in Lean, which a real machine does not
have. `faultless` is about single steps without fuel, and there it is the step
budget.

`mayDiverge` marks a function that may run for ever. It has no obligations of the
class `termination`, so the theorems about termination exclude it.

`Promises p f args t v` says that every `ensures` clause is true of the returned
value `v`, the arguments and the last store `t`. The store matters only for
exclusive parameters: outside `old`, a clause speaks about their final values.
`Requires` and `Promises` use `mean`, a direct meaning of contract expressions on
logical values in [DataGoalSpec](DataGoalSpec.lean). It does not mention terms or
obligations. Division by zero in a contract has the total meaning of Lean.

The types of contract expressions are not checked here. A part of the wrong type
has a default value, such as 0 for a number, in the obligations as well as in
`Requires` and `Promises`. So the theorems hold for an ill-typed clause but say
little about it. The production validator checks these types.

A contract may call specification functions. An instance of `Meaning` gives
each function a value and a truth value for each list of arguments. `Valid`,
`Requires` and `Promises` use the same instance. The execution theorems
are general in that instance. A proof of a particular goal may depend on
the defining equations in [DataGoalMeaning](DataGoalMeaning.lean).

* `Follows p M` says that `M` satisfies the defining equation of every
  specification function on all argument lists, including those excluded
  by its preconditions.
* `meaningFollows` constructs such a meaning for each program with
  `grounded p level = true`. Each specification function calls only functions
  of a lower level, and `says` checks that the body stays inside the
  supported expression forms.
* `meaningUnique` proves that two meanings of such a program that follow the
  definitions agree on every function and all arguments.

The [ledger sum proof](data_lemma_sum.md) supplies a separate construction
for a program whose only specification function has the recognized recursive
sum body. [SumLaw.follows](DataLemmaSum.lean) proves `Follows` for the
whole program. [Laws.existsMeaning](DataLawRoutes.lean) combines this
case with other checks for a whole table of definitions.

[Countdown.follows](DataCountdown.lean) constructs a meaning for
declarations in dependency order. A body can use earlier definitions
through the supported expressions. A two-argument integer function
may also test whether its second input is at most zero, use earlier
definitions in the base case and call itself with the second input
minus one in the other branch. The first argument of a recursive call
must use only earlier definitions. The step permits binary expressions
and conditionals containing these calls.

The construction orders calls first by declaration index, then by the
natural part of the second argument. The proof of `body` rules out
observing the placeholder used for other calls. `unique` shows that
any two following meanings agree on both values and truth at every
declared index and every argument list, including missing arguments
and negative counters. The check reasons about equations. It does
not validate signatures, preconditions or source termination clauses.

The [Norito payload proofs](data_lemma_digits.md) derive three call-site
laws for every meaning satisfying `Follows`. They also give a local
interpretation of the three operations on the nonnegative widths used
in those goals. Existence of a meaning satisfying all 86 linked definitions
on all argument lists remains open.

`goals` does not inspect the bodies of specification functions. `mean`
interprets `SeqPush` and `SeqConcat` in such bodies, including the byte
construction used by `codec`. The contract translator still refuses these
expressions directly in a clause. For a form such as `Coerce`, `mean`
returns a dummy value. `grounded` refuses that form, as checked by
`dummyRefused`.

No premise mentions reached stores, invariants of the proof or the outcome of a
run. The proofs use at most `propext`, `Classical.choice` and `Quot.sound`.

`decode` reads a package with a fixed amount of fuel, 256, and refuses longer
lists. So `fromBytes` and `total` say nothing about a large package.
[DataBytes](DataBytes.lean) makes the fuel a parameter `k`. `Goal.fromBytesAt`
and `Goal.totalAt` have the statements of `fromBytes` and `total` with
`decodeAt k` and `entryAt k`, for every `k`. `decodeAtFixed` and `entryFixed`
show that the definitions above are the case 256. By `agree`, two amounts of
fuel never read two different programs from the same bytes. No theorem says how
much fuel a package needs. The premise `decodeAt k bytes = some p` has to be
established for each package.

The theorems below about `Calls.entry` also use the fixed amount. Those about
`enter` and `Calls.enter` start from the program and not from its bytes.

### One function of a larger program

[DataGoalAlone](DataGoalAlone.lean) replaces `accepts p = true` by
`Static.function p f = true`, the same check for the function `f` alone. The
other premises stay.

| Theorem | Conclusion |
| --- | --- |
| `safeAlone`, `totalAlone` | those of `safe` and `total` about `enter`, without `Ensures` |
| `fromBytesCalls` | `Calls.entry bytes fid args b n`, the machine of the packets on calls, loans, slices and vectors, succeeds with `Promises`, or is rejected with `limit`. |
| `totalCalls` | There is a number of steps from which each run of that machine with nonzero depth and enough fuel succeeds with `Promises`. |

`f` itself has no call, reference, exclusive parameter, slice or `Vec` here. `Alone.refused` and
`Alone.returns` show a program that `accepts` refuses because one function calls
another. The called function returns for every argument.

### Programs with calls

A call of a function with a body uses only its contract. Its obligations
are the preconditions, stated about the arguments, and for direct recursion the
decrease of the measure. Afterwards the result is a new variable that satisfies
the postconditions.

The five console operations have no body. [DataCallFrame](DataCallFrame.lean)
recognizes a public `@builtin` declaration with the matching name, intrinsic,
parameters, `Unit` result and just the `Io` effect. It must have no contract
or divergence annotation. The caller must allow `Io`, supply no ghost arguments
and have no destination for the result. These checks cover the data semantics.
The validator separately checks the exact builtin table, including
positions, local origins, spans and code generation flags. It also admits
scalar constants at calls where this fragment requires a copy.

| Intrinsic | Argument at the call | Event |
| --- | --- | --- |
| `print_int`, `print_uint`, `print_bool` | One `Copy` of an initialized local of type `i64`, `u64` or `Bool` respectively | The type and the value read from the store |
| `print_str` | One literal `Bytes` operand, every byte below 256, despite the empty parameter list | Those bytes |
| `println` | None | The byte 10 |

`readyEvent` in [DataCallFlow](DataCallFlow.lean) shows that the static check
and the store invariant suffice to read the event. With a step available,
`printed` in [DataGoalStack](DataGoalStack.lean) proves that the instruction
uses one tick, preserves the data stack and advances to the next statement.
The generator keeps the symbolic state and versions and introduces no facts or
obligations. Both the safety and termination proofs use this step. The machine
discards event history. These results do not establish formatting, delivery to
the host console, the interpreter's flush on `println`, or behavior on a failed
write.

`read_byte` takes no arguments and writes an `Option<u8>` into a destination.
`byteDecl` and `readTarget` in [DataCallFrame](DataCallFrame.lean) check the
bodyless `@builtin` declaration, the exact result type, the `Io` effect,
empty parameter and contract lists and the builtin span. The caller must
allow `Io`. The generator uses the same contract rule as an ordinary call
with a fresh result. It assumes neither a particular byte nor end of input.

The input argument to the stack machine is an arbitrary `Calls.Oracle`,
a function from a read index to `Option UInt8`. `received` in
[DataGoalStack](DataGoalStack.lean) consumes one tick and advances the
oracle by one response, including when the response is `none`. Subsequent
responses can be arbitrary. The default `Calls.noInput` returns `none`
throughout. The safety and termination statements below quantify over every
oracle. The depth and step bounds for termination may depend on that oracle.
The model assumes a response is available and makes no promise about
blocking or errors in host I/O.

To replay all 257 octet and 513 escape input cases on the canonical Core
from the [Windows comparison](real_goals.md), use the same Lean build and
`LEAN_PATH` as the comparison. From this directory run
`lean --run ReadInputs.lean "$work/inputs"`. The check also tests the next
two responses in the oracle after each call.

The statements are about the machine `Calls.entry` with a stack of activations.
They replace `accepts p = true` by `Calls.accepts rule p = true`, the static
check for programs with calls. `rule` checks the arguments. The theorems hold
for every rule that satisfies `Lawful`, the condition `Lends` of
[DataCallStep](DataCallStep.lean) without an obligation of its own. `handed` in
[DataGoalRule](DataGoalRule.lean) is such a rule by `handedLend`. It accepts
values in order, loans of places that need no comparison of indices, and
fresh byte workspaces together with values.
The theorems also need the obligations of every function with a body, not only
those of `f`:

* `Proved p`: `goals` has an answer for each such function, and the obligations
  outside the class `termination` are valid;
* `Settled p`: the same with all obligations.

| Theorem | Further premises | Conclusion |
| --- | --- | --- |
| `safeCalls` | `Proved p` | For every budget and fuel `Calls.enter` succeeds with `Promises`, or is rejected with `limit`. |
| `fromBytesStack` | `Proved p`, `decode bytes = some p` | the same about `Calls.entry`, with the `Ensures` of [DataCallRun](DataCallRun.lean) |
| `totalStack` | `Settled p`, `Layered p level`, `f.mayDiverge = false` | There are numbers `depth` and `steps`, chosen before the budget, such that every run with at least that depth, at least those steps and fuel above its rank succeeds with `Promises`. |
| `totalBytesStack` | the same, and `decode bytes = some p` | the same about `Calls.entry`, with `Ensures` |

`Layered p level` says that a function which may not diverge calls only itself
and functions of a lower level. Direct recursion is allowed. The obligations say
nothing about a longer cycle of calls. `ringSettled` in
[DataGoalCalls](DataGoalCalls.lean) shows two functions that begin by calling
each other and have only valid obligations, and `ringStops` computes a run of
them that uses up its depth. `layered p` in
[DataGoalLevel](DataGoalLevel.lean) computes the levels and checks them, and
`layeredSound` proves that `layered p = true` gives `Layered`. The production
validator refuses such a cycle with E0910. That it does so for every program
is not proved here.

A shared reference is the value at its place when the call starts. The type of
the place is the one of the parameter, and not a refined type. An array may also
be lent to a slice of its elements, if it is not longer than the limit below.
The callee cannot change what it sees, so its contract speaks about this value
throughout. A value argument may move out of a local before a later reference is
taken. `lentSees` proves that the terms, which all come from the state before
the call, still denote the values that the parameters get.

A shared byte slice can also come from a [Core constant](DataConst.lean).
The declaration and initializer must agree on the U8 array type and
length. Each literal must be a canonical decimal byte. The call rule
checks the slice length limit even for a constant. The slice contributes
a shared parameter and no caller location, live owner or writeback.
[The goal translation](DataGoalCall.lean) relates the resulting list of
bytes to its symbolic term. This rule accepts value arguments and fresh
scratch arguments alongside constants. The rule for loans of caller
places remains separate.

An exclusive reference gives the callee the value at its place, and the place
gets the final value back. The caller knows this value only through the
postcondition. It is a new variable with the type of the parameter, and an array
keeps its length. The lent local then has a new version, the old root with the
place replaced. While the callee runs, the caller's place holds nothing.
`restored` proves that writing the final values back gives the store that these
terms describe. `Kept` says that a function which returns has a complete value
in each exclusive parameter. A callee may be entered with exclusive parameters
from outside as well. `raising` is about such a call.

A slice occurs only as a reference parameter. Its obligations assume that it is
not longer than a limit: 2^64-1 if the package uses a construct of version 0.2,
and otherwise 67108864 for bytes and 65535 for other elements. `most` in
[DataGoalWide](DataGoalWide.lean) computes the limit as Ukehi does. `Requires`
contains this premise as `Within`, so a caller from outside must respect it. A
call inside the program does so by the check on the lent place. The caller also
learns that an exclusive slice kept its length. This is not in the contract. It
holds because no statement changes the length of a slice, and `Spans` is proved
for every run that returns. After a loop, a new version of a slice has the length
of the one it replaces.

No argument may name the local of an exclusive reference a second time, not even
another field of it. Ukehi accepts two references to different elements and asks
for a proof that the indices differ. `goals` answers `none` for them, and the
rule `handed` refuses them.

The proof of safety is by induction on the fuel of the evaluator, and that of
termination by induction on the level and, inside, on the measure of the
arguments. The induction over statements is the one that is used for a single
function.

The obligations of the class `specWf` say that a contract is defined. They are
generated and compared, and the theorems have them among their premises because
they quantify over all of `gs`. The proof does not use them.

## The argument

A logical value (`Image`) has no box and no hole. `Sees` relates it to a stored
value. A symbolic state has binders, facts and one term for each local that has
a value. The invariant says that some choice of values makes every fact true
and every term equal to the value of its local.

* [DataGoalPlace](DataGoalPlace.lean): the term of a path denotes the component
  that the program finds there. The term of the root after a write denotes the
  root with that component replaced. Through a payload it is the constructor
  applied to the old fields with one replaced.
* [DataGoalStep](DataGoalStep.lean): if an operation faults, one of its claims
  is false. Otherwise its term has the value that the operation stores.
* [DataGoalJoin](DataGoalJoin.lean): after a join, the new versions take their
  values from the path that ran. The equations and facts of the other paths
  are guarded by a test that is false. At a loop, `cut` gives each modified
  local a new version and keeps all other terms.
* [DataGoalLoop](DataGoalLoop.lean): invariants at the entry and at the back
  edges, the order on measures, and the selector of the exit join. The order
  is well founded for lists of one length because the old component is not
  negative.
* [DataGoalSwitch](DataGoalSwitch.lean): exactly the test of the arm that runs
  is true. The equations of the pattern give the bound locals their payloads.
* [DataGoalFlow](DataGoalFlow.lean), [DataGoalWhile](DataGoalWhile.lean) and
  [DataGoalAll](DataGoalAll.lean): one structural induction over statements. It
  covers nested loops and `Break` and `Continue` of every depth.

The induction is done once for all theorems. `Logic` collects what differs: for
safety a bound on the remaining steps, for termination the existence of one, and
with calls what is known about the functions that are called. In the second case
a loop is an induction on its measure.

The generator repeats some checks on its own output, for example that each
term uses only variables that exist and that a path returns to a loop head with
the terms it needs. If one failed, `goals` would answer `none`. The proof uses
these checks instead of theorems about the generator. They never fail in the
comparison below.

## The fragment

* Types: `Unit`, `Bool`, the machine integers, `Array`, `Struct`, `Option`,
  `Enum` with and without payloads, and `Box`, in any nesting up to depth 64. A
  reference parameter may be a `Slice` of such a type. A clause may also use
  `MathInt`, and `Seq` as the view of an array or a slice.
  Boxes enter as arguments, because only an intrinsic creates one.
* Operands: constants, `Copy`, `Move`. Only `print_str` may use a `Bytes`
  literal. A condition and a checked index may not be a `Move`.
* Right-hand sides: `Use`, `Unary`, `Binary` with all operators, `Cast` with and
  without wrapping, `Load` and `Len` at a path, `Struct`, `Array`, `Repeat`,
  `Some`, `None`, `Variant`, `Tag`, `Unbox`, `Unpack`. `Eq` and `Ne` compare
  values of one type, also aggregates.
* Paths of `Field`, `Index` by a checked local, `Deref` of a box, and `Variant`
  followed by a field.
* Statements: `Let`, `Assign` and `Drop` at a path, `BoundsCheck`,
  `VariantCheck`, `Assert`, `If`, `Switch` with all patterns, `While`, `Break`, `Continue`,
  `Return`, `Unreachable`. The labels of a `Switch` must differ, and a wildcard
  must be the last arm.
* A [ghost snapshot](DataGhostBind.lean) binds a view of a local slice of
  machine integers to a fresh immutable ghost sequence after the parameters.
  The proof-only name is available to assertions and lemma arguments.
  [Ghost.sound](DataGhostSound.lean) extends the valuation without changing
  the store or the map used by executable operands. `Ghost.emptySlot` proves
  that a typed store has a hole at that coordinate. [Kernel controls](DataGhostCases.lean)
  check both element widths used by the fixtures and reject malformed
  destinations, read attempts and missing bindings.
* A ghost `If` can guard a single assertion with an empty else arm.
  [The generator](DataGoalGen.lean) checks the guard's definedness at
  the outer site. It checks the assertion's definedness and truth at
  the inner site with the guard among the hypotheses. The join keeps
  the original variables and adds `C ∨ ¬C` and `C → A` for guard `C`
  and assertion `A`. [The step proof](DataGoalFlow.lean) derives this
  implication from the inner obligation. Its `UnguardedFact` control
  fails if the join unconditionally assumes `A`.
  [The kernel cases](DataGhostCases.lean) distinguish a reachable false
  assertion from an unreachable one. They reject an assumption, extra
  statements and a nonempty else arm.
* A ghost `LemmaCall` in an executable body requires a lemma with a body.
  The generator checks argument definedness and raises the preconditions.
  Before adding the conclusions to the facts, it raises each one as a
  separate `lemmaLaw` obligation under the preceding hypotheses.
  [Laws.valid](DataLawRoutes.lean) proves the recognized instances under
  `Follows`. These extra goals are counted separately from Ukehi's goals.
* `Call` of a function with a body. Its arguments are values, and shared or
  exclusive references to places of the type of the parameter, or to an array for
  a slice. The local of an exclusive reference occurs once in the call. The call
  has no ghost arguments, and a function that may not diverge calls only such
  functions. A call may drop the result only if its type is `Unit`.
* `Call` of the five console output operations or `read_byte` in
  [Programs with calls](#programs-with-calls), and calls with
  [fresh byte workspaces](scratch.md) or read-only byte array constants.
* Contracts: `requires`, `ensures`, `decreases`, `invariant` and `mayDiverge`.
  Clauses use locals, `result`, `old`, literals of all types above, bounds of
  integer types, arithmetic, comparisons, connectives, conditional expressions,
  `let`, machine operations, fields, `Tag`, `View`, the length, elements and
  updates and subranges of a sequence, `forall` and `exists` over ranges and
  types, `Match` on numbers, `Bool`, `Option` and enums, and calls of specification
  functions, whose parameters and results may also be sequences.

`goals` answers `none` for everything else:

* calls in which another argument or an index names the local of an exclusive
  reference, other constant loans, ghost arguments, calls of functions
  without a body except those console calls and `read_byte`, `RangeCheck`, `Spawn`, `WithLock`,
  ghost statements outside the forms above, `Coerce`, other uses of `Bytes`,
  range projections and so parts of a slice;
* in contracts `Coerce`, `SelfValue`, `Capacity`, calls of executable functions
  and lemmas, `SeqPush`, `SeqConcat`, maps, sets, binders of a sequence type and
  of `MathNat`;
* refined and recursive types, slices as values or inside another type, `Vec`,
  `Shared`, `Mutex`, `Atomic` and `Task`;
* ghost parameters, contract cases, trait contracts and other intrinsics;
* a binder of a type without values, such as an enum without variants;
* statements after one that always leaves the block;
* a contract in which nested binders share an identity, and a `Bind` pattern on an
  enum without payloads.

If one statement or clause of a function is outside, the function has no answer.
Only the bodies of specification functions are not examined, as described above.

The static checker has two limits of its own. The result of a call goes to an
immutable temporary that no argument names. The analysis of a loop has to settle
within four rounds for each local and 64 more.

## What is tested

The theorems are about the Lean generator. That Ukehi generates the same
obligations for executable functions is tested, not proved.

[programs.mkt](observers/programs.mkt) builds programs with the production
builders, passes them through the production validator and runs the production
generator. [programs.txt](observers/programs.txt) holds the directed ones, and
`s1_random.mkt`, `s1_owners.mkt` and `s1_speech.mkt` draw the others.
It writes each obligation with its variables replaced by the positions of
their binders. [DataGoalVM](DataGoalVM.lean) decodes the same Core bytes, runs
`goals` and compares the text of every line: site, class, names and
types of the binders, hypotheses in order and claim. Descriptions and spans are
not compared.

Ukehi also has obligations for each specification function: that its body is
defined, that a recursive one terminates, and the range of its result. `goals`
has no counterpart, and the comparison leaves them out. The theorems do not need
them, because a meaning gives every argument a value. The range of such a result is a
hypothesis only of obligations of the class `specWf`, which the proof does not use.

| Programs | Functions | Obligations | Equal |
| --- | --- | --- | --- |
| `instance` | 25 | 83 | all |
| `case` | 24 | 55 | all |
| `aggregate` | 73 | 213 | all |
| `table` | 384 | 467 | all |
| `scalar` | 593 | 4911 | all |
| `mixed` | 594 | 4350 | all |
| `owned` | 286 | 1245 | all |
| `calls` | 12 | 34 | all |
| `network` | 569 | 4060 | all |
| `loans` | 8 | 14 | all |
| `lent` | 557 | 3828 | all |
| `changes` | 11 | 33 | all |
| `given` | 589 | 3281 | all |
| `slices` | 29 | 149 | all |
| `limits` | 155 | 176 | all |
| `sliced` | 571 | 3645 | all |
| `contracts` | 12 | 80 | all |
| `spoken` | 484 | 1867 | all |
| Total | 4976 | 28491 | all |

The counts include an empty `main` in each of the 941 packages. The obligations
are 2880 of `overflow`, 711 of `divZero`, 1392 of `shift`, 1110 of `bounds`,
945 of `variant`, 197 of `unreachable`, 3604 of `precondition`, 1788 of
`invariantEntry`, 1646 of `invariantPreserved`, 2652 of `termination`, 3730 of
`postcondition`, 130 of `assertion` and 7706 of `specWf`. The functions contain
1783 loops, 1984 branches, 1352 `Switch`, 3620 `Call`, 151 `Break`, 151
`Continue`, 1129 `Drop`, 125 `Unbox` and 130 assertions. The calls pass 4313
shared and 3406 exclusive references.

* `instance` holds the functions of the next section in seven packages. The check
  also requires that each decoded package is the one written in Lean.
* `case` holds directed programs for joins, dead arms, shadowed locals, loops
  that leave through several exits, loops that return in the head, nested
  loops, `Continue` to an outer loop, lexicographic measures and functions
  that may diverge.
* `aggregate` holds directed programs for the conditions of each type, all
  literals, reads and writes at paths, both checks, equality of aggregates, all
  patterns of `Switch`, boxes, quantifiers and sequence expressions.
* `table` holds every operator and every cast at each of the 11 integer types.
* `scalar` holds functions of a seeded generator with nested branches and loops.
* `mixed` adds two aggregate types to each random function, with literals,
  paths, checks, `Switch` and contracts about components. These types are `Copy`.
* `calls` holds directed functions with calls: with and without a result, in a
  loop and in branches, with aggregates as arguments and results, with recursion
  on one and on two measures, and with functions that may diverge.
* `network` holds random functions that call the earlier ones and themselves.
* `loans` holds directed programs that lend a parameter on, fields, elements and
  the content of a box, also next to a value that moves and in a recursive call.
* `lent` holds random functions like those of `network`. About half of their
  parameters are shared references. The arguments are locals, fields and
  elements.
* `changes` holds directed programs with exclusive references: two in one call,
  one passed on, fields, elements, a payload, the content of a box, an array, a
  struct with a box, next to a value that moves, in a loop and in recursion.
* `given` holds random functions of which each parameter is an exclusive
  reference, a shared one or a value. The functions assign to their exclusive
  parameters, also to parts of them, and lend them on.
* `slices` holds directed programs with slices in two packages, one of version 0.2
  and one without its constructs: the length, elements that are read and written,
  in branches and in loops, two slices in one loop, rows of arrays, parts of an
  element, a slice, an array and a field that are lent on, and recursion with a
  measure that names the length.
* `limits` holds 41 small packages with two functions on slices and one more
  construct each, such as a 128-bit type, a `Drop` or a payload. The limit in the
  obligations shows whether Lean finds the same constructs of version 0.2.
* `sliced` holds random functions like those of `given` with one or two more
  parameters that are slices. The arguments are slices, arrays and fields.
* `contracts` holds directed contracts and assertions: calls of specification
  functions with values, propositions, aggregates and sequences, also inside each other,
  `Match` on options, enums, numbers and `Bool`, also inside each other,
  subranges, and these forms in invariants, measures and assertions.
* `spoken` holds functions like those of `mixed` and `network` in which parts of
  the contracts are replaced by such expressions. A precondition without a
  binder is also asserted before some statements, sometimes inside `old`.
* `owned` holds random functions on boxes and structs with boxes. They move,
  unbox, drop and replace parts, write through boxes, and take an `Option` of a
  box apart. Both ends of a branch own the same locals.

Six programs with two exclusive references into one local, a ghost statement
other than `Assert`, a refinement or a contract expression outside the fragment
are refused by `goals`.

### Real packages before console support

The generated packages above follow the forms that this file proves something
about. The same comparison was therefore made once for nine packages that were
written for other purposes: the seven acceptance fixtures, and Norito with its
SHA-2 library in the release form that `libraries/sources.toml` pins. The frozen
compiler wrote their Core.

| Package | Functions with a body | Same obligations | Obligations | Refused |
| --- | --- | --- | --- | --- |
| Norito | 153 | 151 | 1,932 | 2 |
| its SHA-2 library | 25 | 25 | 395 | 0 |
| `mask` | 3 | 1 | 1 | 2 |
| `divrem` | 6 | 5 | 10 | 1 |
| `search` | 6 | 4 | 28 | 2 |
| `transfer` | 5 | 4 | 20 | 1 |
| `codec` | 6 | 4 | 20 | 2 |
| `fill` | 5 | 4 | 36 | 1 |
| `ledger` | 4 | 2 | 8 | 2 |
| Total | 213 | 200 | 2,450 | 13 |

In that comparison the two generators agreed on every function that `goals`
accepted. It refused the other 13. They call `print`
or `println`, which have no body in Core, or they contain a lemma call or a ghost
`let`. In Norito these are `put_le` and `put_prefix` of `payload`.

Equal obligations are not yet a theorem about these packages. The theorems for
programs with calls need an answer of `goals` for every function with a body in the
program. The SHA-2 library is the only one of the nine that has it. For Norito and
the seven fixtures the refused functions leave that premise open, also for runs
that never enter one of them. The theorems about one function of a larger program do
not need that premise, but they cover only functions without calls and loans. Each theorem has its other premises as well, among
them the static check and that the obligations are valid. This comparison
establishes neither.

The archive `real-goals-20261224` holds the Core, both transcripts and the
scripts for the earlier comparison.

No difference was found, so this comparison gives no defect of Ukehi. The
validator refuses `Move` and `Drop` of a `Copy` type, and a `Bind` pattern on an
`Option` with a `Copy` payload. The theorems cover these forms, but the
comparison cannot exercise them. The printed text omits the carrier argument of
a conditional term.

### Acceptance programs after console output and before lemma support

The [real package comparison](real_goals.md) checks the generated obligations
against Ukehi and separately records the static check and a bounded run of
`Calls.enter`. Run it from the repository root with a matching compiler.

```sh
sh formal/lean/audit/S1/real_goals.sh --work /path/to/new/folder \
  --suite acceptance --makotoc target/makoto/bin/makotoc --print-controls
```

| Package | Bodies matching Ukehi | Matching obligations | `Calls.accepts handed` | Entry result |
| --- | --- | --- | --- | --- |
| `mask` | 1/3 | 1 | false | `u8 0` |
| `divrem` | 6/6 | 11 | true | `unit` |
| `search` | 6/6 | 36 | true | `u8 0` |
| `transfer` | 5/5 | 20 | true | `unit` |
| `codec` | 5/6 | 25 | false | `unit` |
| `fill` | 5/5 | 42 | true | `unit` |
| `ledger` | 3/4 | 15 | false | `invalid` at site 1 after two ticks |

At this stage the seven programs went from 24 of 35 bodies and 123
obligations to 31 bodies and 150 obligations. Every admitted transcript
matched. All seven passed `layered`. The generator still refused `mask`'s
`main` and `toggle_twice_restores`, `codec`'s `wire::round_trip` and
`ledger`'s `ledger::transfer`. These bodies use lemma calls or ghost
bindings. The [current comparison](real_goals.md) includes support for
these constructs. A returning entry by itself proves no obligation valid.

[DataCallInstance](DataCallInstance.lean) checks the live Boolean read and the
exact literal and newline bytes. Its negative examples include a move, an
absent local, a wrong intrinsic or module, a missing effect, a result
destination and an out-of-range byte. The real package controls change
`transfer`'s `report` to remove the caller effect, replace the literal or
supply a wrong scalar type.

## The example programs

[DataGoalInstance](DataGoalInstance.lean) and
[DataGoalCases](DataGoalCases.lean) apply the theorems.

* `product(n, m)` multiplies two numbers from 0 to 100 by counting in two nested
  loops. It has a contract, three invariants for each loop and two measures.
  `productValid` proves all its obligations. `multiplies` concludes from `total`
  that for all such `n` and `m` and enough steps the call from package bytes
  returns `n * m`.
* `fill(v)` writes `v` to the four elements of an array in a loop with a bounds
  check, an assignment through an index and a quantified invariant. `fillValid`
  proves its obligations. `fills` concludes that for every `v` and enough steps
  the call returns the array with four times `v`.
* `area(s)` takes the payload of one variant of an enum in a `Switch` with a
  wildcard. `areaValid` proves its obligations. `takes` concludes that for every
  number the call on `Line` with this number returns `Some` of it.
* `next(x)` adds one without a precondition. `nextFalse` proves that its
  overflow obligation is not valid. `nextFaults` proves that the run on
  `2147483647` stops with `overflow`.
* `pick(a, i)` reads an array of four elements at an arbitrary index.
  `pickFalse` proves that its bounds obligation is not valid. `pickFaults` proves
  that the run at index 4 stops with `bounds`. So the premise on the obligations
  is needed.

[DataGoalCalls](DataGoalCalls.lean) applies the theorems about calls to these
packages.

* `twice(n)` calls `bump` two times for `n` from 0 to 99. `chainSettled` proves
  the obligations of every function in the package. `adding` concludes that each
  run returns `n + 2` or reaches a limit.
* `down(n)` calls itself with `n - 1` until it reaches zero. `descending`
  concludes that for each `n` that is not negative there are a depth and a number
  of steps from which every run returns zero.
* In the package `loose` the function `twice` has no precondition. `looseFalse`
  proves that the precondition of its first call is not valid. `looseFaults`
  proves that a run at the largest number stops with `overflow` in `bump`.
* In the package `lent` the function `both(q)` lends its pair two times to `peek`,
  which returns the first field plus one. `lentSettled` proves all obligations.
  `lending` concludes that for each pair with a first field `n` from 0 to 100
  there are a depth and a number of steps from which every run returns `2n + 2`.
  `lentRefused` shows that the rule for values alone refuses the package.
* In the package `grown` the function `lifts(n)` copies `n` to a variable and lends
  it two times to `raise`, which adds one to its exclusive parameter.
  `grownSettled` proves all obligations. `lifting` concludes that for each `n`
  from 0 to 100 every run with enough depth and steps returns `n + 2`. `raising`
  concludes that a call of `raise` from outside leaves `n + 1` in the parameter.

[DataGoalStated](DataGoalStated.lean) has a specification function `double`. The
function `sum(n)` returns `n + n`, asserts that this is `double(n)` and promises
it. `statedSettled` proves its obligations for every meaning that follows the
definition. `summing` concludes that for each `n` from 0 to 1000 every run with
enough depth and steps returns `2n`. It takes the meaning from `meaningFollows`,
so its statement does not mention one.

[DataGoalRows](DataGoalRows.lean) has a function `writes(s, x)` that stores `x` in
the first element of an exclusive slice, and a function `keeps(n)` that lends it
an array of its own and returns the first element. `rowsSettled` proves all
obligations. `writing` concludes for every slice of numbers that is not empty and
not longer than the limit that every run of `writes` with enough depth and steps
leaves `x` in the first element. `keeping` concludes that `keeps(n)` returns `n`.

`multiplies`, `fills`, `takes`, `adding`, `descending`, `lending`, `lifting`,
`raising`, `summing`, `writing` and `keeping` have a premise that the bytes decode
to the program. For the bytes that the
compiler writes this is tested by the comparison
and not proved.

## Controls

* Eighty-five changes to the generator, to a statement or to an example must
  fail at a named theorem. For scalars they include a missing claim for
  overflow, a missing divisor claim, a shift count that may equal the width, a
  cast without its claim, equations and facts of a join without their guard,
  the wrong branch test, a lost arm, a lost `Break` or `Continue`, the wrong exit
  test, an invariant without its entry or preservation goal, a local that
  changes and is not cut, a measure that may stay equal or be negative, a
  missing postcondition, a postcondition on the last instead of the first
  values of the parameters and the reverse, and an open `Unreachable`.
* For aggregates they include an index that may equal the length, a missing
  variant claim, a wrong length of an array, an element condition or a
  quantifier one position too long, a write to another field, payload fields
  lost in a write, a tag range that misses a variant, a payload equation for
  another field, a wildcard without the negated tests, and an arm of a `Switch`
  without its state or its obligations.
* For calls they include a missing precondition, a precondition about the values
  of the caller, an argument of another type, a callee without obligations, a
  start without `Requires`, a wrong result, a recursion without its decrease,
  a measure that rises, and calls inside one level. For shared references they
  include a place of another type, a rule that skips the references, and
  a wrong result.
* For slices they include an array of other elements or one that is too long, a
  limit that is one too small or too large, a condition on one element too many, a
  slice that is stored in a local, an argument beyond the limit, a new version of
  length zero, a final value that may be shorter, and a write behind the end.
* For exclusive references they include a postcondition of the callee about the
  value at the start or about the locals of the caller, a wrong length, a final
  value in the wrong place or of another type, a place whose term is not compared
  with the one that was lent, a lent local that keeps its term,
  a local without a new version, a wrong set of exclusive parameters, and a
  contract that takes the final value for the old one.
* For contracts and assertions they include an assertion without its claim, a
  call with one argument too many, a subrange with exchanged ends, a `Match` whose arms
  are exchanged, untested, or bound to another payload, a name that two scopes
  share, a wrong default, a definition that may call itself, a body whose form has
  only a dummy value, and a specification function with another body.
* Two of them change `DataBytes`: a guard that encodes with other fuel than it
  read with, and a wrong radix in `packQuick`. The first guard would still be
  sound. It shows that `represents` is about the definition as written.
* Thirty-eight changes to Ukehi must be noticed by the comparison in named
  functions. Nine of them concern calls: no precondition, no decrease, a lost
  postcondition of the callee, a loan of a `bool` that is taken to be true, and
  for exclusive references no facts about the final value, a lost length, a
  postcondition about the old value, a lost write-back, and new versions in the
  reverse order. Ten concern contracts and assertions, among them a lost
  precondition or result of a specification function, an unchecked subrange, an
  arm without its test or with the first payload, and an assertion without its
  claim or without its fact. Five concern slices: each of the three limits, and the
  length after a call and after a loop.
* The report records the digest of every source of the generator. The complete
  run changes each module of `toolchain/obligations` in a copy of the source
  tree and requires that the measured digests differ.
* The replay checks every module with `leanchecker` and the assumptions of
  every theorem.

## Not covered

* Calls that pass a part of a slice or a `Vec`, calls in which another argument or an
  index names the local of an exclusive reference, calls of intrinsics such as the
  one that creates a box, and calls with ghost arguments
* That the validator refuses every cycle of calls except direct recursion
* `Vec`, heap allocation, tasks, verification of lemma bodies and ghost
  statements outside assertions, slice snapshots and calls described above
* The contract expressions listed above
* A general existence theorem for mutually recursive definitions,
  self-recursive definitions outside the ledger sum rule or specification
  bodies outside the supported forms
* The obligations of specification functions, and the types of contract expressions
* Refinement types, recursive types and contract cases
* That Ukehi equals `goals` on all programs
* The checkers that establish validity. `Valid` is a statement in Lean. How a
  certificate of Kamotsu or a proof in Saniwa implies it is not part of this
  proof.
* The compiler and the front end

## Reproduction

Build Kamotsu and `makoto-seed` from this checkout. `KAMOTSU` names the first,
`MAKOTO_TOOLS` the directory of the second (`target/toolchain`). A fresh run also needs Lean 4.30.0
and `leanchecker` on the path.

```sh
cd formal/lean/audit/S1
sh data_goal.sh --work /path/to/new/folder --jobs 2
sh data_goal.sh --archive /path/to/new/folder
```

`--work` builds the [generator](observers/programs.mkt) and its [38
changes](../../../native/raw_runs/goal_changes) from the modules of the
validator and of `toolchain/obligations`, replays all 90 modules of the
[plan](../../../native/raw_runs/goals.plan) with `leanchecker`, audits their
assumptions, runs the comparison and all controls. `--archive` runs neither
the generator nor Lean. The [Makoto
driver](../../../native/raw_runs/src/obligations.mkt) inventories the
canonical Core and ordered obligations. It checks the Lean results, the
Lean sources and every recorded observation, and assembles the complete
report. If a source of the generator has changed since, it names the file on
standard error and still accepts the archive. `--generated NEW` runs the present
generator and compares its files with the
[recorded digests](../../../native/raw_runs/generated.txt). The real package comparison above has its own driver.

| Record | Report SHA-256 |
| --- | --- |
| Generator in Makoto | `795775f47d5b30c660da5e38f6c5508904cbd4379890c43db2d513e801786b2d` |
| December 25 snapshot, in Rust | `2b9d4705dc622b5453d5c3aaa07124360e875c5e013e5210b7c2d53f2fa72311` |
| First publication, in Rust | `db2a787e5488dfd28c0059e15b516d18356520c71472fe2efa05914594c35e1c` |

The reader accepts only the first digest. It covers everything in the report
except the digests of the generator's own modules, which the report also has.
The other two records covered 87 Lean modules and 85 altered proofs. The
sources of the snapshot, including `data_goal.rs`, which some comments in the
Lean files still name, are in Git revision `7013f4fc`. The numbers of
packages, functions and obligations of each class are the published ones.

The console, input and workspace extensions change the source digests of the call and goal
packets and of downstream packets that import those modules. Preserve
historical reports with their matching revisions. For each family of
`data_call.sh` (`--family values`, `loans`, `slices` or `vectors`), and for
`data_goal.sh` and `data_cert.sh`, a new pin requires a full `--work` run,
review of the new report and controls, and replay with `--archive`. A digest
mismatch fails the replay.
