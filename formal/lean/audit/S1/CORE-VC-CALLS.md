# From rules 2 to mixed-width procedure calls

[Calls.from_bytes](CoreVCCallStable.lean) extends the
[scalar Core proof](CORE-VC.md) to direct value calls anywhere in
nested conditional blocks. The program can contain arbitrary numbers
of private procedures, arguments and call sites. Table order is
independent of call order. The checker inspects every syntactic call,
including calls in untaken arms and unreachable functions.

The general theorem starts from a decoded Core projection, successful
independent regeneration and comparison with the complete ordered
inventory, and validity of its raw propositions. For each ordinary
private procedure and every admitted argument list, it produces one
terminal store and integer result. The result fits the return type,
the store has the declared machine types, parameters keep their entry
values, and every postcondition holds. At every sufficient block and
call-stack depth the following two computations produce that **same**
answer.

* [dispatch](CoreVCCalls.lean) executes the body with an arity and
  precondition test at each function entry.
* [direct](CoreVCCallStable.lean) executes the bodies without either
  entry test. Both computations retain checked operations, assertions
  and branch tests. Neither checks postconditions dynamically.

The block budget must be at least the checked structural bound. The
stack budget must exceed the initial function's rank. A supplied
natural-number rank for each function is a candidate ordering. The
generator checks strict decrease at every call and rejects a cycle or
an invalid ordering. Execution never reads ranks or raw propositions.
Admission requires the declared arity, machine ranges and all entry
preconditions. Behaviour on inputs outside this domain can differ.

## Reproduce the complete audit

Use Python 3.11 or later, Lean 4.30.0 and its matching `leanchecker`.
From the root of a frozen source tree with locked offline Cargo
dependencies and the release compiler built in its own target, run

```sh
python3 -OB formal/lean/audit/S1/core_vc_calls.py --release --jobs 2 \
  --kamotsu target/release/kamotsu --report /tmp/core-vc-calls.json
```

The [driver](core_vc_calls.py) reobserves the Core, raw syntax and
released proposition text of the [source package](core_vc_calls/main.mkt)
and two source edits. It replays 40 modules before the assumption audit
of 61 conclusions. The audit follows dependencies transitively and
permits only `propext`, `Classical.choice` and `Quot.sound`. It also
runs `leanchecker` on the audit module.

The native steps run in disposable packages with the evidence cache
disabled and Lean outside the tool path. A private compiler copy is
hashed before and after the run. The unreviewed baseline must produce
all eight receipts, pass independent verification, and reproduce the
same lock, artifacts and evidence on a locked rebuild. Both edits must
fail release at exactly the predicted open goal. Omitting `--kamotsu`
skips these native steps. The JSON report records which checks ran,
the tool versions and digests, the goals and all audited names.

## How the proof composes

1. [Argument substitution](CoreVCCallArgs.lean) decodes by-value
   operands, checks each type against the corresponding formal slot
   and reads the concrete arguments in order. It proves that the
   freshly initialized callee frame realizes the symbolic
   substitution. Every precondition uses the caller's prior facts.
   The preconditions do not assume one another.
2. [The return proof](CoreVCCallReturn.lean) binds the actual result
   and destination separately. It proves every instantiated promise
   using the returned frame, preserved parameters and actual result.
   Earlier binder values are unchanged. The [call step](CoreVCCallStep.lean)
   uses these facts to justify the caller's continuation.
3. [The block proof](CoreVCCallBlock.lean) allows either arm to call
   other procedures. The call step composes with the existing
   mixed-width store, assertion and guarded join rules. Allocation
   order spans both arms. The untaken arm supplies no invented
   return value.
4. [The table proof](CoreVCCallTable.lean) first derives the
   obligations of every ordinary procedure from the ordered goal
   inventory. The local proof uses a lower-ranked callee hypothesis.
   The `stack` theorem discharges it by induction, executing each
   callee body and establishing its complete return contract.
5. [The stability proof](CoreVCCallStable.lean) shows that increasing
   both budgets preserves any success. The computation with the entry
   tests removed returns the same complete frame and value. The
   final `sound` and `from_bytes` theorems need no hypothesis of
   callee correctness, termination or a chosen call trace.

## Production graph and controls

The baseline contains 8,859 Core bytes with tagged SHA-256
`0ceb3bf347a5e47f7a64c9d96dad6d226f3c8141f1bb26b6f020a0dcdb8bc59d`.
The main function is empty. The theorem covers all three other
procedures directly, including inputs never called by main.

| Index | Procedure | Rank | Calls | Original goals |
| --- | --- | ---: | --- | --- |
| 5 | `distance` | 2 | `gap(x,y)` or `gap(y,x)` according to the strict comparison | Two preconditions and two postconditions |
| 6 | `widen` | 0 | None | Checked cast and postcondition |
| 7 | `gap` | 1 | `widen(x)` then `widen(y)` | Checked subtraction and postcondition |

The ordered statements are digest-pinned before insertion as Lean types.
Lean checks the full rendered line lists against the raw syntax. Eight
literal proofs discharge the printed propositions. The eight `aligned`
theorems apply their typed proof arguments to each binder and original
premise in order, including Boolean comparison results. The resulting
`from_statements` theorem discharges raw validity. `Distance.checked`
applies the general theorem to the observed bytes. These proofs do not
consume native witnesses.

[Distance.exact_distance](CoreVCCallExample.lean) proves the exact
absolute difference for every pair of integers in −128 through 127.
It derives the sorted subtraction from the actual `gap` contract and
uses the original branch, call, temporary and assignment instructions
to identify the selected result. Both executions return a value in
0 through 255 at all block budgets of at least 32 and stack budgets of
at least 3. The controls include both orders of the two opposite
endpoints and equal arguments.

| Edit | Only open native goal | Independent failure |
| --- | --- | --- |
| Strengthen the callee ordering to strict inequality | `main::distance#s5.precondition.1` | With 0 and 0 the monitored call fails. Execution without entry tests returns 0. |
| Reverse the subtraction | `main::gap#s5.postcondition.1` | With 0 and 1 both executions return −1. This violates the caller's lower bound. |

For both edits the generated proof supplies a concrete counterexample
to the raw goal and rejects the original inventory. The
[execution controls](CoreVCCallControls.lean) refute the entire
`Checked` conclusion for each program. Eleven separate linkage tests
exercise a legal call, wrong arity, wrong argument type, a shared
argument, three invalid destinations, a recursive edge, a builtin,
the entry and a missing target. Other controls reject all-zero ranks
and inadequate structural depth. The distance example exhausts a stack
of depth two.

## Boundary

The general result concerns exactly the [CoreVC subset](CORE-VC.md#boundary)
extended by checked acyclic private value calls into integer-returning
procedures, with a fresh temporary destination and no ghost arguments.
The standard builtins and optional empty unit entry are checked
structurally. They cannot be call targets. Loops, early returns,
recursive calls, reference or move arguments, destruction, host effects
and concurrent execution remain outside this extension.

The arbitrary-table theorem requires raw validity. The transport from
literal printed types is specific to this package. The compiler and
observer, source-to-Core link and native receipt linkage remain external
to the kernel proof. The interpreter and generator share checked syntax
decoding. The proof gives no correspondence to the deployed machine
runtime or universal Rust goal-generation theorem.

## Direct native replay

A [separate execution proof](CORE-VC-NATIVE.md#direct-receipts-for-calls-loops-and-recursion)
uses the eight Distance receipts in place of the statement proofs.
It checks each released payload and derives the same all-input result
for this example. The file and digest bindings remain external.
