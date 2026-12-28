# General S1 soundness for whole-word loans

[OpenLoans.sound](OpenLoans.lean) takes a successful package check and
proves a canonical Core projection exists. For **every** projection of
the same bytes it proves [Verified](OpenLoansVerified.lean) and the
[receipt ledger](OpenLoansLedger.lean). The theorem quantifies over
programs, evidence, a prelude and a [kernel model](../NativeProof/DirectAffineGoal.lean)
with the four audited arithmetic functions. It requires no named fixture,
expected list of obligations or caller-supplied proof of their validity.

[OpenLoans.family](OpenLoans.lean) combines this implication with
[OpenCore](OPEN-CORE.md). The supplied profile selects the scalar or
loan interpretation before checking. Each keeps its own semantics and
limits. The profiles here are Lean audit choices. The native release
profile remains `makoto-linear/4` at S0.

## What is proved

1. [The checker](OpenLoansLedger.lean) parses and re-encodes both Core
   and Ofuda, checks the supported declarations and call graph,
   regenerates the ordered goals and checks statement and evidence
   identities. It associates each named evidence file with its row.
   [Arithmetic replay](OpenLoansEvidence.lean) links the compiled
   claim and every ordered hypothesis to the original goal. Witness
   row lengths can suggest cuts before splits at a control join.
   Every branch still has to pass the kernel. The implication uses
   `Certified.valid` through `all_valid`. No arithmetic result follows
   solely from an identity comparison.
2. [The decoder](OpenLoansDecode.lean) preserves all function positions.
   It uses the [mutable procedure decoder](MutDecode.lean) on every
   ordinary declaration, including the unit entry. The designated
   `main::main` has no parameters or contracts and cannot be a call
   target. Its body can contain real work. The first five positions
   are checked builtins. [A second traversal](OpenLoansSource.lean)
   cross-checks each translated call at its exact Core statement index.
   `Verified.original` recovers the caller and callee declarations,
   destination, target, original argument list and parameter modes.
   For every argument position and root, membership in the exclusive
   writeback list is equivalent to that exact mutable root argument
   in the decoded statement.
3. [fromGoals](OpenLoansVerified.lean) proves `Makoto.S1.Correct`,
   entry termination and a successful entry run from the empty frame.
   For a procedure, `Verified.procedure` takes any initialized vector
   of U32 arguments at the declared arity satisfying the actual
   preconditions. It proves termination, existence of a completed run
   and validity of the proof annotations on **every** run. Every
   non-cut outcome returns with a typed frame, all parameters live,
   shared and by-value parameters frozen, and the postconditions
   evaluated with both initial and final values.
4. [At and Stack](OpenLoansPaths.lean) describe a finite prefix to a
   call. They use actual sibling runs, test values, completed loop
   rounds and nested invocations. They do not require the preceding
   proof annotations to be true or any intermediate procedure to
   satisfy its precondition. The [loop proof](OpenLoansRound.lean)
   handles any number of back edges including continues. [Reachability](OpenLoansReach.lean)
   recovers the live symbolic context by induction. [Ready](OpenLoansReady.lean)
   derives preparation, callee admission, strict call descent and
   preservation of the caller frame from the regenerated obligations.
   The only initial domain premise for a stack is the root precondition.
5. [Transfer](OpenLoansTransfer.lean) gives distinct exclusive roots,
   excludes every other use of such a root by the same call, and
   checks result destinations. The paused caller lacks the lent words.
   A normal call step ending at a particular state is equivalent to
   a callee return followed by the corresponding writeback. Such a
   return exists. For **every** return, each restored root receives
   the exact final word from its callee parameter, that parameter
   is cleared by the transfer operation, and slots outside the edits
   and result destination are unchanged. `Verified.restore` packages
   the successful call, its callee run and the restored frame.

## Boundaries

The fragment has private procedures over U32 words, Boolean temporaries
for tests, unit or word returns, arithmetic, checks, conditionals,
nested ranked loops, early returns, break and continue, direct calls
to lower-ranked procedures and decreasing self calls. It permits
whole-root shared and exclusive loans and nested reborrowing. Calls
must meet the decoder and generation restrictions, including the
supported expression syntax, bounds and direct arithmetic evidence.
Failure leaves that package unchecked.

This is an S1 result for [the translated mutable semantics](MutCore.lean).
The prefix relation is defined on those commands and S1 runs. There
is no claim here of correspondence to all traces of the Rust interpreter
or the scalar small-step machine. The proof does not establish source
elaboration, completeness of goal generation against Rust, signature
validation, metadata provenance, image execution, field or slice loans,
general moves, destruction, other intrinsics, tasks or interleavings.
The overall S1 gate remains open.

## Evidence

The [entry fixture](OpenLoansMain.mkt) initializes two words to 9 and
17, lends the first and shares the second. The callee reborrows the
first into a second procedure. [The package theorem](OpenLoansSample.lean)
derives acceptance from the actual bytes and three certificates. It
proves that for **all pairs of U32 inputs** the update terminates,
writes the second word to the first slot and preserves the second.
[The entry theorem](OpenLoansEntry.lean) exhibits both stack pushes,
their transfer proofs and a successful S1 run returning unit with
slots 17 and 17. The unit convention uses the internal result 0.

[Two edits](OpenLoansNegative.lean) have universal refusal proofs.
Replacing the entry by an assertion of `0 = 1` followed by return
passes structural decoding and generates three obligations. A concrete
run has a false proof annotation. This contradicts S1 correctness, so
no package with those Core bytes can pass. Passing the same root as
both mutable and shared fails decoding of the loan table.

The [VM exercise](OpenLoansVM.lean) checks all eleven ordinary and
locked release fixtures with the supplied arithmetic kernel. Only the
entry fixture has a new specialized acceptance theorem.

| Fixture | Receipts | Fixture | Receipts |
|---|---:|---|---:|
| swap | 6 | recursion | 4 |
| mixed | 8 | combined | 11 |
| ahead | 4 | early | 6 |
| branch | 3 | jump | 7 |
| loop | 13 | deep | 10 |
| entry | 3 | **Total** | **75** |

Each package is checked with both file orders. Per package the VM
rejects ten package or prelude edits and three mismatches in the
ordered evidence or plan list. Separately it re-encodes each of the
75 receipts with zero weights, requires that the changed bytes still
decode, and rejects it against the regenerated goal with the original
plan. This last check bypasses the package file-name test. There are
218 negative VM checks in total.

## Reproduction

Run from the repository root with Python 3.12 and a Kamotsu built from
this checkout. The [sample and audit drivers](open_cases/README.md)
run in temporary packages and have focused tests with synthetic inputs.
Set `evidence` to the directory containing `s1/report.json` and
`s1/releases` for this audit.
The offline comparison reconstructs the input inventory, parent
sources, generated proofs and audit scripts without running Lean.

```sh
check_open_loans() {
  python3.12 -OBS formal/lean/audit/S1/combined.py --stage loans \
    --bundle target/services-02/qualification-sail-20261221/s1 \
    --parent target/services-02/qualification-inner-20261221/s1 "$@"
}
check_open_loans --archive "$evidence/s1"
```

For a fresh build put Lean 4.30.0 and `leanchecker` on `PATH`.
The default rebuilds 306 parent modules, including the scalar
audit and mutable procedure proofs. It then builds and independently
checks all 24 new modules.

```sh
ulimit -S -s 65520
work=$(mktemp -d)
check_open_loans --releases "$evidence/s1/releases" --work "$work/checked" --jobs 2
cmp "$work/checked/report.json" "$evidence/s1/report.json"
```

Incremental replay trusts the specified prior objects after matching
every regenerated parent source. It rebuilds all 24 new modules.

```sh
check_open_loans --releases "$evidence/s1/releases" --checked "$work/checked" \
  --work "$work/repeat" --jobs 2
cmp "$work/repeat/report.json" "$evidence/s1/report.json"
```

To regenerate the release inputs, set `kamotsu` and `observer` to the
frozen executables with the digests in [loan_counter.py](loan_counter.py).
[The release driver](open_loans_release.py) copies the pinned tools,
hides Lean and elan from the tool path and uses disposable packages.
It runs build and verify in unreviewed mode, repeats from a fresh
package with the same lock and checks image, Ofuda, lock and witness
bytes for equality. The S0 observation of the compiler and observer
is separate from the Lean theorem.

```sh
python3.12 -OBS formal/lean/audit/S1/open_loans_release.py \
  --kamotsu "$kamotsu" --observer "$observer" --out "$work/releases"
diff -qr "$work/releases" "$evidence/s1/releases"
```

The qualification used two workers. It rebuilt and independently
checked all 306 parents from source in 799 seconds, then used those
objects for the 24 new modules and controls in 258 seconds. The
declaration audit examined 334 theorems, allowing only `propext`,
`Classical.choice` and `Quot.sound`. Six transitive dependency
scans included 33 required dependencies and seven exclusions for
`OpenLoans.sound`. The transfer scan excludes package parsing and
the concrete example. The acceptance theorem for the actual entry
is required by the scan of the entry run.

The 51,279-byte report has SHA-256
`d8dfad76c64dcc2a33874f65f4e2f7bd81da10ca27dffa537d2d07e5fa95585a`.
