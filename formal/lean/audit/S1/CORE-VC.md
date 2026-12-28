# From mixed-width Core to executable correctness

[CoreVC.from_bytes](CoreVCRelease.lean) applies to arbitrary accepted
procedure tables. Given canonical Core bytes, a successful independent
comparison with the ordered rules-2 inventory and validity of every raw
goal, it proves correctness for every decoding of the bytes. The proof
uses no preselected function, list of input values, branch trace, proof
receipt or assumed correspondence theorem about the Rust generator.

For each private procedure the conclusion quantifies over every argument
list of the declared arity and machine types satisfying its preconditions.
It gives a final local store and return value. At **every** execution
depth at least as large as the accepted structural bound, the independent
Core interpreter returns that same store, all reached assertions hold,
all reads are defined, checked writes fit their destinations, the
parameters retain their entry values and the result satisfies every
postcondition. Execution fails on an absent source, a failed assertion,
an invalid Boolean guard or an out-of-range result. These failures
cannot produce a successful return.

The [call extension](CORE-VC-CALLS.md) proves correctness across acyclic
tables of mixed-width procedures. The [recursive extension](CORE-VC-REC.md)
adds direct self-calls with lexicographic measures. It proves existence
and uniqueness of the terminal frame and result, including for execution
with entry tests removed. Both extensions check complete inventories and
take raw statement validity as an input to the general result. The
[loop proof](CORE-VC-LOOP.md) covers top-level sequential loops with
branching heads and bodies. The [direct receipt bridge](CORE-VC-NATIVE.md)
derives validity from checked scalar evidence within its supported fragment.

## Reproduce

Use the pinned Lean 4.30.0 compiler and `leanchecker`, Python 3.11 or
later and the repository Rust toolchain. Run in a frozen source tree
with a dedicated Cargo target directory. With an immutable, matching
release compiler, run the following command from the repository root.

```sh
python3 -OB formal/lean/audit/S1/core_vc.py --release --controls --jobs 2 \
  --kamotsu target/release/kamotsu --report /tmp/core-vc.json
```

The [Makoto statement bridge](render/README.md#corevc-statement-proofs)
quotes the inventory and individual rows, checks the reviewed literal
types and renders the proof modules. Set `S1_RENDER_DRIVER` to
its absolute path to reuse a build. Otherwise the host builds it using
`--kamotsu`, `KAMOTSU` or the `kamotsu` on the tool path.
Omitting `--kamotsu` still runs the production Core and goal observer and
the independent Lean proofs. It skips fixture releases, receipt identity
checks and verifier replay. Omitting `--controls` skips the three edited
programs. The optional report records the audited names, observer Core
digests, original obligation IDs and expected open goal for each edit.

The main run with controls rechecks 34 Lean modules before the assumption
audit of 64 conclusions. The supplementary integer-domain run below has
its own source package and uses the same generator.

## What Lean checks

* [CoreVC](CoreVC.lean) defines the accepted expressions and direct
  execution with explicit failure over decoded `Schema.Stmt` blocks. Only initialized
  slots can supply values. Literal parsing uses canonical decimal digits.
  Integer arithmetic in contracts is mathematical. Data comparisons are
  Boolean values, distinct from propositions.
* [CoreVCGoals](CoreVCGoals.lean) independently constructs raw terms from
  symbolic operands. Allocation numbers are shared across sibling arms
  but binder positions are local to each path. An overflow obligation
  precedes the new equation and range fact. A successful assertion is
  available to subsequent obligations. Every syntactic arm contributes
  its obligations, even for an infeasible guard.
* [CoreVCValues](CoreVCValues.lean) and [CoreVCStore](CoreVCStore.lean)
  prove evaluation, carrier and allocation lemmas. Fresh bindings
  preserve the entire earlier valuation, including overwritten locals.
  Initial symbolic slots come from declared parameters only.
* [CoreVCSteps](CoreVCSteps.lean) and [CoreVCBlock](CoreVCBlock.lean)
  prove refinement by induction on the generator's structural bound.
  [The shared join proof](FlowJoin.lean) justifies guarded joins for all
  integer values and Boolean slots. It shifts the right arm's declarations
  and facts, retains guards and binds fresh versions to the selected
  predecessor. The untaken arm needs scope and the common binder prefix.
  It requires no invented concrete execution.
* [CoreVCTable](CoreVCTable.lean) checks procedure and statement order,
  arguments, conclusions at return and coverage of the entire function
  table. [CoreVCRelease](CoreVCRelease.lean) checks signed term sorts,
  rules version, unique obligation IDs, ordered binders, hypotheses,
  claims and every rendered statement line. `unique` rules out two
  different accepted inventories for the same program at a fixed bound.

## Production cases

[The source package](core_vc/main.mkt) produces 8,706 bytes of canonical
Core. The observer reads the raw Ukehi terms and converts occurrences to
declaration positions by binder identity. The independent reader checks
the serialized Core tree. There are two independent proofs of all eight obligations.

* `Sample.all_valid` proves the raw goals by considering every declared
  Boolean value and solving the resulting integer inequalities.
* [The statement bridge](render/src/bridge.mkt) pins the eight reviewed
  statement strings before their use as Lean types. `statement_bytes`
  checks the complete ordered text line by line, retaining every delimiter.
  `literal0` through `literal7` prove those types directly. Each
  `aligned` theorem accepts a proof of its original statement, instantiates
  the integer binders from the raw valuation, obtains Boolean binders from
  the zero-or-one carrier facts and applies the supplied proof to every
  original premise in order. The transport uses no arithmetic solver.
  `from_statements` combines the eight results into `Valid observed.goals`.
  `via_statements` applies the general theorem without an assumption of
  validity for this package. The concrete procedure results below use
  this second route.

Neither proof consumes a native witness. The optional native run uses
the unreviewed release mode. It separately checks eight receipts, the
independent verifier and an identical locked rebuild with Lean outside
the tool path. It supplies no human approval.

[CoreVCExamples](CoreVCExamples.lean) instantiates the general proof on
both observed procedures. The signed routine takes every i32 input and
returns an i16 between 0 and 100. The unsigned routine returns the exact
sum for each pair of bytes whose sum is at most 255. The two procedures
exercise nested branches, writes in both arms, an empty alternative,
checked arithmetic, a post-join assertion, narrowing and widening casts,
a precondition and multiple postconditions.

The generated controls refute each changed raw proposition.
[CoreVCFaults](CoreVCFaults.lean) independently checks that execution
fails at an admitted input and refutes the table-correctness conclusion.
Each modified package retains eight goals and the native check requires
exactly the indicated failure.

| Edit | Open goal | Input |
| --- | --- | --- |
| Increment the inner result by two | `main::clip#s9.assert.1` | 99 |
| Increase the limit to 32,768 | `main::clip#s10.overflow.1` | 32,768 |
| Allow a byte sum of 256 | `main::offset#s3.overflow.1` | 255 and 1 |

Further controls reject a different rules version, missing and reordered
goals, changed statement lines and a fully reprinted, well-typed set of
true replacement claims. Each of the three edited packages rejects
reuse of the original inventory. The assumption audit follows the dependencies of each checked
conclusion and permits only `propext`, `Quot.sound` and `Classical.choice`.

## Every integer width

Run the [supplementary check](core_vc.py) separately.

```sh
python3 -OB formal/lean/audit/S1/core_vc.py --widths --release --jobs 2 \
  --kamotsu target/release/kamotsu --report /tmp/core-vc-widths.json
```

[The second package](core_vc/widths.mkt) has an identity procedure for
each of u8, u16, u32, u64, u128, usize, i8, i16, i32, i64 and i128, plus
checked i8 negation. Its 12,212 Core bytes and 13 goals are independent
of the nested-branch example. The release, typed statements, original
raw propositions and execution use the same checks as above. The supplementary
run replays 29 modules, 27 shared with the main check, and audits 39
additional conclusions.

[CoreVCWidths](CoreVCWidths.lean) specifies all 11 intervals as explicit
decimal constants and checks their agreement with the model and the
corresponding declarations. For every integer type, `all_inputs` proves
that admission is equivalent to membership in its closed interval and
the decoded procedure returns its input. `extremes` specializes this to
both endpoints and excludes the two adjacent integers. These exclusions
concern argument admission. They make no claim about runtime checks on
ill-typed arguments.

The negation procedure returns the arithmetic negative of every admitted
input from −127 to 127. `minimum` checks a distinct boundary case.
The i8 value −128 fits the input slot, violates the precondition, and
makes the independent executor fail if supplied directly. This is the
expected behavior for the unrepresentable result 128.

## Boundary

The fragment supports all eleven Core integer types, including 64-bit
`usize`, and Boolean local slots. It includes scalar value arguments,
immutable parameters, checked addition, subtraction, multiplication,
signed negation and non-wrapping integer casts, comparisons, copies,
mutable local assignments, assertions, arbitrary nesting of conditional
blocks with normal joins, and one final integer return. The fixture
uses depth 64. The theorem is parametric in the accepted block bound.
The expression parser rejects specifications beyond its 128-level
budget. Unsupported syntax and incomplete generation fail the comparison.
The five built-in print declarations and an optional empty unit entry
are recognized structurally. No call to them is accepted.

Execution and generation share the checked decoding of expressions and
instruction operands. Their evaluation and symbolic allocation are
separate. The Rust observer, compiler invocation and receipt linkage
remain outside the kernel. The result is conditional on an exact inventory
match and the raw propositions. It does not prove that Rust always emits
the right inventory, that the production validator accepts only valid
programs, or that the machine implementation realizes this interpreter.
The generator excludes calls, loops, early returns, noncopy data, loans,
destruction, concurrency, public contract cases, ghost definitions and
other rule families. The separate u32 control-flow and ownership proofs
are not composed here. Full S1 remains open.
