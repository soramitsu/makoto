# One S1 package check for scalar programs and mixed ownership

[General.declarations](CombinedCore.lean) starts from one successful check
of the Core bytes, Ofuda, named evidence files and prelude. It gives a
canonical Core projection and a theorem for **every** projection of those
bytes. It covers the unit entry and every ordinary procedure, including
unused procedures. The theorem quantifies over the package, inputs, scalar
generation budget and [arithmetic kernel model](../NativeProof/DirectAffineGoal.lean).
It takes no premise about the truth of the generated claims.

The [S1 charter](../../../../kotowari/00-charter.md#4-trusted-computing-base-and-assurance-stages)
asks for such an implication for Core in general. This proof covers the
programs accepted by the Lean checker below. The release profile is still
`makoto-linear/4` and the assurance stage remains **S0**.

## The checked implications

* [Dispatch](CombinedGeneral.lean) decodes and re-encodes the Core first.
  If any local after the five builtins has an integer type other than
  U32, it uses `OpenCore.check (.general n)`. Otherwise it uses
  `Combined.check`. Dispatch depends on the Core alone. A failed check
  ends the attempt. Integer width selects a checker but does not
  establish that its syntax, goal or receipt checks will succeed.
* [Scalar soundness](OPEN-CORE.md) gives the machine semantics, entry and
  procedure results for its accepted fragment. [Mixed soundness](Combined.lean)
  obtains the ordered [ledger](CombinedLedger.lean), including canonical
  bytes, statement identities, evidence association, regeneration and
  arithmetic validity. The row lengths of a certificate guide branch
  exploration. Each claimed contradiction still has to pass the checker.
  Mixed replay uses at least 1,024 scheduler steps. The Rotate termination
  goal needed more than the earlier estimate of 256. Exhaustion fails closed.
* [Interface](CombinedSurface.lean) recovers the actual procedure row,
  parameter modes, box positions, name, arity, return kind, requirements,
  promises and decreasing measures. `Domain raw xs` requires the original
  arity, U32 values and satisfaction of the translated requirements.
  [Every](CombinedCore.lean) supplies the matching S1 procedure and proves
  termination and a return. Each return satisfies the translated promises,
  leaves all parameters initialized, preserves the arguments that are not
  exclusive, and empties every local owner slot. The old and current
  parameter states in each promise are the states of that invocation.
* [Prefix completion](CombinedPrefix.lean) holds for arbitrary S1
  `Program S V`, including nondeterministic atomic transitions.
  `Observation.complete` fills a cut in a termination tree with a completed
  run. The induction preserves the already traversed branch, sequence
  prefix, earlier loop rounds and nested caller context.
  `Observation.progress` derives a contract-satisfying completion of every
  cut from correctness, the declared precondition and totality flag.
  [Verified.prefixes](CombinedGeneral.lean) supplies a joint ownership
  trace for that completion. A cut can be inside a child. The theorem
  does not require the partially executed frame to have drained already.

## Mixed calls

[The decoder](CombinedDecode.lean) accepts whole `Box<u32>` arguments,
results, forwarding, moves, unboxing and drops alongside value, shared
and exclusive U32 arguments. Both the owner plan and the payload commands
come from the same Core. [The table check](CombinedTable.lean) compares
each lowered call with the original statement index and argument list.
It checks both arms of branches and all loop components. Every moved
owner has its original argument position. The child receives boxes in
exactly those positions. Exclusive edits refer to the original mutable
arguments.

[Transfer](CombinedTransfer.lean) obtains the real child precondition
from an operationally reached call. It proves absence of conflicting
uses of exclusive roots, writeback from the corresponding child
positions and release of the loans. [Boundary](CombinedCall.lean)
joins this result to the [owner update](CombinedBoundary.lean). It proves
that each moved owner was live, is removed before result installation,
and carries the very word of the corresponding child box. The moved
roots are distinct. Exclusive arguments occupy separate positions.
Untouched owners survive, with matching word contents after writeback.

[Protection](CombinedProtect.lean) propagates the reached prefix through
the command tree, using actual earlier rounds when a loop restarts.
[Trace](CombinedTrace.lean) contains the nested child trace at each call.
The child runs on the entered state, produces the result used for
resumption and drains all of its owner slots. [Synchronization](CombinedSync.lean)
inducts on the entire execution, including recursive children. Each
completed payload return lifts to a trace with the same input, output,
value and assertion annotation. Projection recovers that execution.
[Verified](CombinedVerified.lean) also applies to each invocation on a
stack reachable from an admitted root. No bound on loop iterations or
dynamic call depth is a hypothesis of these results.

## Checks on real releases

| Release family | Packages | Receipt occurrences | Result |
| --- | ---: | ---: | --- |
| Earlier scalar programs | 9 | 53 | Accepted |
| Earlier loan programs | 11 | 75 | Accepted |
| Earlier box programs | 3 | 7 | Accepted |
| Mixed ownership programs | 3 | 17 | Accepted |
| Additional Count, Guarded and Nested fixtures | 3 | 28 | Accepted |
| Prior array, record and slice programs | 8 | 93 | Outside the dispatcher |

The main [VM exercise](CombinedVM.lean) runs the first four rows with
the scalar syntax budget set to 64. All 26 packages passed in both file
orders. It refused 260 package edits, 78 changes to the ordered series
and 152 zeroed certificates. The [additional census](loan_cases/src/census.mkt)
checks both file orders for the last two rows and records the chosen
checker, successful goal generation, package verdict and evidence count.
It enumerates every directory containing Core, Ofuda and the evidence
directory under those two supplemental roots. The alternative scalar
fixtures have different Core and Ofuda bytes. Counts include repeated
receipt contents across releases. The corpus total is 29 accepted
packages out of 37, or 180 of 273 receipt occurrences in accepted
packages. It is a measurement of this archive only.

The new fixtures exercise specific interactions.

* [Pass](combined/pass.mkt) transfers a box through a child which also
  updates an exclusive argument from a shared argument. [Acceptance](CombinedSample.lean)
  checks all four receipts in the logic. For every five U32 inputs,
  [selectedReturn](CombinedSelect.lean) proves the caller can return
  its first payload for a positive flag and the second for zero.
  Both paths write the original shared value to the destination,
  preserve the shared value and drain the owners.
* [Rotate](combined/rotate.mkt) exchanges exclusive words while rotating
  owners in a ranked loop. The unit entry calls the exchange procedure
  and checks both returned values.
* [Descend](combined/descend.mkt) recursively passes boxes in reversed
  order and reborrows the exclusive and shared arguments.

[The structural controls](CombinedNegative.lean) prove rejection of
seven mutations of the actual decoded Pass call independently of any
old digest mismatch. [Production controls](open_cases/README.md) also
exercise one false source change for **each** of the 17 original goals,
six invalid ownership changes and three damaged certificates. The
expected errors are K0201 and K0301 at the selected obligation, E0650
or E0652 for invalid ownership, and O0804 for damaged evidence.

## Where the theorem stops

The interface theorem refers to the Lean interpretations of the Core
clauses and body. The formal checker regenerates the statements it
checks. Extending the implication to ordinary production acceptance
would require a proof that every such accepted program, obligation and
evidence stream has the formal interpretation and verdict used here.
Equivalence to the production interpreter is also open. A difference
in statement order, parameter binding, accepted arithmetic or runtime
writeback would matter to that correspondence.

The mixed path requires an empty user type and constant table, no
separate specification functions, lemmas or examples, ordinary supported
procedures and a unit entry. It checks direct calls, decreasing self
recursion, ranked loops and explicit control exits. The scalar path
retains its own [generation restrictions](OPEN-CORE.md#generation-and-boundaries).
The checker retains finite parser, expression and proof planning bounds.
A successful ordinary release can therefore be outside this theorem.

All eight excluded supplemental packages decode successfully and fail
goal generation in the selected checker. They use fixed byte arrays,
record paths or slices. [Length proofs](LOAN-LENGTHS.md) and
[private-counter proofs](LOAN-RECOGNIZE-RELEASE.md) still apply with
their own hypotheses and conclusions. They do not establish the full
declaration and receipt judgment used here. Partial field moves,
general aggregate borrowing, allocation, destructor implementations,
tasks, other intrinsic effects and unrestricted recursive schemas are
open. A drained abstract owner frame is not a proof of physical memory
reclamation. No verifier, compiler or installed profile was changed.

## Reproduction

Use Python 3.12 and a Kamotsu built from this checkout for the
[sample and audit drivers](open_cases/README.md). Run from the repository
root with the qualification trees unpacked. The two offline comparisons
recompute the serialized inputs
and match the pinned reports without invoking Lean.

```sh
set -eu
q=target/services-02
d=formal/lean/audit/S1
packet="$q/qualification-integrated-20261222/core"
effects="$q/qualification-effects-20261221"
bundle="$q/qualification-sail-20261221/s1"
dispatch="$q/qualification-dispatch-20261221/s1"

check_combined_core() {
  python3.12 -OBS "$d/combined.py" --bundle "$bundle" \
    --parent "$q/qualification-inner-20261221/s1" --loans "$effects/s1" \
    --boxes "$effects/boxes" --agreement "$effects/agreement" "$@"
}
check_combined_census() {
  python3.12 -OBS "$d/combined.py" --stage census \
    --bundle "$bundle" --dispatch "$dispatch" "$@"
}
check_combined_core --archive "$packet"
check_combined_census --archive "$packet"
```

For a fresh proof replay put Lean 4.30.0 and `leanchecker` on the path.
The following rebuilds all 340 imported and 27 new modules. The optional
`--checked PATH` on `check_combined_core` reuses a previously checked
[agreement tree](BOX-AGREEMENT.md). It explicitly trusts those objects
after comparing every regenerated parent source. The supplemental census
uses the completed main tree after checking the report and source hashes.

```sh
ulimit -S -s 65520
work=$(mktemp -d)
check_combined_core --work "$work/checked" --releases "$packet/releases" --jobs 2
cmp "$work/checked/report.json" "$packet/report.json"
check_combined_census --checked "$work/checked" --out "$work/census.json"
cmp "$work/census.json" "$packet/census.json"
```

To regenerate the production examples set `compiler` and `observer` to
the pinned Kamotsu and observer binaries identified by
[loan_counter.py](loan_counter.py). The driver freezes both binaries,
hides Lean and elan, uses private source copies, checks release bytes
with the verifier and performs a locked rebuild.

```sh
python3.12 -OBS "$d/open_loans_release.py" --family combined --kamotsu "$compiler" \
  --observer "$observer" --out "$work/releases"
diff -qr "$work/releases" "$packet/releases"
python3.12 -OBS "$d/open_loans_release.py" --family combined --kamotsu "$compiler" \
  --releases "$work/releases" >"$work/controls.log"
cmp "$work/controls.log" "$packet/controls.log"
```

The audit checks 301 theorem declarations against `propext`,
`Classical.choice` and `Quot.sound`. Nine dependency walks include
50 required declarations and six exclusions for `General.declarations`.
The 83,172-byte main report has SHA-256
`48230871b33aa2f9d7e92e5cbaf47e3b7d0fd38d6d704ce7e98f7e4067042f78`.
The 22,411-byte supplementary report has SHA-256
`7a79d904f6ac09e255a6ba0b8349cb0cea9f3e38e9fb26ab934f6cc9e25c3158`.
