# S1 soundness for scalar Core

[OpenCore.sound](OpenCore.lean) takes a successful Boolean check of an
arbitrary package, prelude and arithmetic kernel model. It obtains a
canonical Core projection, the ordered receipt ledger, and a proof of
[Verified](OpenCoreRelease.lean) for **every** projection of those bytes.
There is no count-program premise, template matcher or bound on runtime
loop iterations in this theorem.

The proof has three entry points.

* [fromGoals](OpenCoreRelease.lean) takes successful structural generation
  and validity of every generated goal, for any rank assignment and
  structural budget. It proves the S1 obligations and correctness for
  every argument vector. It uses no receipt or package hypotheses.
* [bytes](OpenCoreRelease.lean) obtains validity from ordered arithmetic
  replay. [ledger](OpenCoreLedger.lean) checks Core and Ofuda decoding,
  regenerated claims, aligned files and identity fields, and each
  certificate. The key proof steps are `Verify.complete_list` and
  `all_valid`. Identity equality alone cannot establish any arithmetic
  claim.
* [sound](OpenCore.lean) also states the equivalences between S1 safety,
  machine observations and the source evaluation rules. Those
  equivalences have separate proofs for arbitrary programs, including
  malformed or unaccepted inputs.

## What the translated program does

[The translation](OpenCoreProgram.lean) preserves function table positions
and uses one S1 program per argument vector. Every method is total on
its specified domain. The distinguished entry requires a final unit
return. A procedure starts at an ordinary nonentry position at least
five, with its actual statement list, checked argument arity, typed
frame and true source preconditions. The conclusion supplies an entry
and an actual terminating run. It also supplies a decoded body for
each private procedure and handles every admitted input, independently
of whether the entry calls that procedure.

One S1 loop round consumes a single [machine step](CoreVCMixedMachine.lean).
The Core stack implements calls, returns, branch selection, loop tests
and restorations. The S1 program uses no direct `Code.call` instruction.
The operation [delta](OpenCoreTransition.lean) has no proof argument,
contract test or fuel. The branch returns when the stack is empty.
A stuck nonempty stack produces a fault. A successful return from an
admitted procedure satisfies its actual result expression, result
bounds and postconditions, leaves a typed frame and preserves parameters.

The loop invariant requires a finite valid continuation to the specified
result. The order requires the same property of the successor and is
well-founded on all configurations. These conditions are logical
obligations. [Generation](OpenCoreGenerate.lean) establishes them from
the nested block, loop and recursion proofs, before applying
[Makoto.S1.sound](Soundness.lean).

* [direct_iff](OpenCoreDirect.lean) eliminates this invariant. S1
  correctness is equivalent to a plain machine prefix reaching a
  terminal frame satisfying the declaration, with valid labels at
  **every** reachable transition for each admitted invocation.
  [Safety](OpenCoreSafety.lean) proves termination, exclusion of
  unbounded prefixes, validity and strict descent at each step, and
  uniqueness of the non-cut outcome.
* [observe](OpenCoreObserve.lean) equates all S1 runs, after forgetting
  their proof annotations, with raw machine prefixes and outcomes.
  Arbitrary finite cuts and stuck faults are included.
  [returns_iff](OpenCoreInverse.lean) equates returns with big-step
  `FullTrace.Eval` plus result evaluation. Its reverse reconstruction
  proof covers every work item and arbitrary initial frame.
* [nested](OpenCoreNested.lean) places a source derivation under an
  arbitrary continuation and produces a well-bracketed trace. Each
  push matches its pop by target and arguments, with inner calls
  strictly inside. [history](OpenCoreTrace.lean) identifies every
  reachable labelled trace as a prefix of the same complete trace.
  The preorder event list includes the callee frame and result. Each
  event satisfies the callee's declaration.

## Generation and boundaries

[The new checker](OpenCoreLedger.lean) has an explicit mode. The
`general n` mode uses `n` for structural traversal of statements, nested
blocks, loop writes and rank discovery, including in the unit entry.
It fails if generation exhausts that budget. [The table
proof](OpenCoreTable.lean) uses table rank for cross-function calls
and an immutable entry tuple for self recursion. [The execution
proof](OpenCoreUnbounded.lean) obtains a sufficient evaluation depth
and then removes the budgets from the execution result.
[General.sameChecker](OpenCoreCompatibility.lean) proves equality at
32 with the earlier structured checker for every package. The
`structured` and `mixed` modes retain the existing checkers and their
original limits. Failure in one mode never retries another mode.

The fragment is specified by [the header](CoreVCTable.lean),
[scalar expressions and bodies](CoreVC.lean), [mixed block
generation](CoreVCMixed.lean), and [entry checks](CoreVCStructuredEntry.lean).
It covers supported scalar assignments, arithmetic, checks, conditionals,
nested ranked loops, lower-ranked direct calls and decreasing self calls.
Numeric procedures have one final scalar return. The entry is unit.
Parsing, expression decoding and receipt planning retain their existing
bounds. The theorem imposes no claim of completeness for these checks.

The result concerns the Lean Core semantics and formal package checker.
It does not cover general ownership and borrowing, moving individual fields,
destruction, arbitrary effects, concurrent execution, other intrinsic
contracts, unrestricted recursion, or full equivalence to the Rust
frontend, release verifier, interpreter or generated machine code.
The family theorem takes the formal arithmetic kernel model as a
parameter. The concrete application uses the production-pinned model.
This result leaves general S1 and the overall assurance stage open.

## Evidence

The [Count application](OpenCoreCount.lean) proves acceptance at 64
from the actual Core, Ofuda, prelude and eight arithmetic certificates.
It proves `count(x) = x` through S1 for all 256 byte inputs. The main
entry returns unit with slots `[9, 9, 255, 255]`. A separate
[45-statement expansion](OpenCoreLong.lean) exceeds budget 32 and
regenerates the same eight claims at 64. The proof reuses their
mathematical validity only after re-generation. This modified program
has no asserted release identity.

[The false program](OpenCoreNegative.lean) adds a supported assertion
of `0 = 1` to the table in place of the old entry body. Generation
succeeds with nine goals. One concrete transition reaches a stuck
check and the S1 run faults. Every successful generation of this
program has an invalid goal list. No evidence can make any of the
three modes accept a package decoding to that program.

Lean and `leanchecker` checked 19 new modules. The declaration audit
checked 146 theorems against `propext`, `Classical.choice` and
`Quot.sound`. Six transitive dependency checks include 43 required
dependencies and 12 exclusions for `sound`. The `returns_iff` check
excludes both receipt replay and `Makoto.S1.sound`. The `fromGoals`
check also excludes the concrete rank finder.

[The VM exercise](OpenCoreVM.lean) separately checks these archived
packages. Only Count has a new specialized byte theorem.

| Release | Receipts | Entry transitions | Procedure transitions for 0, 1, 9, 255 combined |
|---|---:|---:|---:|
| Count | 8 | 4,785 | 4,814 |
| Guarded | 8 | 4,795 | 4,830 |
| Nested | 12 | 10,593 | 10,644 |

Each passed with the original and reversed evidence file orders. Each
refused ten altered packages or preludes, including missing, duplicated,
empty and corrupt receipts, and two exhausted bounds. The VM also
faulted on the false assertion and ran four longer Core variants with
28, 40, 64 and 100 additional assignments.

## Reproduction

From the repository root, set `KAMOTSU` to a compiler built from this
checkout. Set `evidence` to the
directory containing this audit's `s1/report.json`. The offline
comparison reconstructs the parent sources, scripts and evidence
inventory. It does not run Lean.

```sh
check_open_core() {
  bash formal/lean/audit/S1/open_core.sh \
    --bundle target/services-02/qualification-sail-20261221/s1 "$@"
}
check_open_core --archive "$evidence/s1"
```

The [proof plan](loan_cases/open_core.json) lists the 19 new modules,
65 required theorems and six dependency scans. The Makoto driver
reconstructs the mixed parent tree, checks the source hashes, selects
the transitive imports, and binds the VM arguments to the sorted
evidence files. The Combined audit adds `--export-sources NEW_FILE`
to obtain just the checked parent and proof sources.

For a fresh rebuild use Lean 4.30.0 and `leanchecker` on `PATH`.
The default builds the 240 parent modules and all new modules.

```sh
ulimit -S -s 65520
work=$(mktemp -d)
check_open_core --work "$work/checked" --jobs 2
cmp "$work/checked/report.json" "$evidence/s1/report.json"
```

The full cold rebuild took 790 seconds on Apple silicon with two
workers. It compiled and independently rechecked all 259 modules.
Its 42,805-byte report matched the reports from both incremental
runs byte for byte.

An incremental run uses `--checked` to trust prior objects after
checking every regenerated parent source. The first such run used
the previously checked [step](LOAN-STEP.md) tree. Only the 19 new
modules are rebuilt in incremental mode.

```sh
check_open_core --checked "$work/checked" --work "$work/repeat" --jobs 2
cmp "$work/repeat/report.json" "$evidence/s1/report.json"
```

The canonical report SHA-256 is
`a2480e132d58c2d481a4e8ff6d4684371002e91dfafb9c4197e222ca22d8677c`.
