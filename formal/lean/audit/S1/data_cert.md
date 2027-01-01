# Accepted certificates make a program correct

[Valid obligations](data_goal.md) make a run correct. The
[direct checker](../NativeProof/MixedReceipt.lean) and the
[bounds checker](../NativeProof/BoundsReceipt.lean) prove that accepted
certificate bytes make a raw goal true. This packet joins the two. For the
scalar fragment, the bytes of a package and accepted certificates imply that
each run returns with its postconditions or exhausts its budget. If termination
is covered as well, a run with enough steps returns.

## What is proved

`question ids keep d g` in [DataCertGoal](DataCertGoal.lean) turns an
`Obligation` into declarations, a claim and premises of `Raw`. It answers
`none` for a form that the raw syntax cannot express with the same meaning.
`ids` gives each variable its raw identity, `keep` selects hypotheses and `d`
is the evaluation depth of the checker.

| Theorem | Premises | Conclusion |
| --- | --- | --- |
| `distinct` in [DataCertGoal](DataCertGoal.lean) | `question ids keep d g = some q` | The identities of the binders are distinct. |
| `agrees` in [DataCertTerm](DataCertTerm.lean) | `term xs ids d t = some (k,r)`, and the environment holds the values of the binders | The raw term `r` has a value, and it is the value of `t`. For a formula it is `true` exactly when `t` holds. |
| `faithful` | `question ids keep d g = some q`, and a valuation that fits the binder types | There is a typed assignment on which the claim, and each selected hypothesis in its place, is `some (.p true)` exactly when the `Term` holds. |
| `transfers` | `question ids keep d g = some q`, and `q` holds for every typed assignment | `g.Valid p` |
| `exact` | `question` with all hypotheses gives `q` | `g.Valid p` if and only if `q` holds for every typed assignment |
| `certified` in [DataCertRun](DataCertRun.lean) | `c.covers k g = true` | `g.Valid p` |
| `certifiedRun` | the premises of `fromBytes`, with `Settled k p g` for every `g ∈ gs` outside the class `termination` in the place of validity | the conclusion of `fromBytes` |
| `certifiedTotal` | the premises of `total`, with `Settled k p g` for every `g ∈ gs` in the place of validity | the conclusion of `total` |
| `certificatesRun`, `certificatesTotal` | the same, with `coversAll k cs gs = true` for a list `cs` of certificates | the same |
| `certificatesCalls`, `certificatesCallsTotal` in [DataCertAlone](DataCertAlone.lean) | the premises of the row above, with `Static.function p f = true` in the place of `accepts p = true` | the conclusions of `fromBytesCalls` and `totalCalls`. Other functions of the program may have calls, loans, slices and `Vec`. |
| `certificatesStack`, `certificatesStackTotal` in the same module | the premises of `fromBytesStack` and `totalBytesStack`, with `Covered k p cs` in the place of `Proved p` and `Settled p`, and `layered p = true` in the place of `Layered`. `Covered` says that `coversAll` is `true` for each function with a body | the conclusions of `fromBytesStack` and `totalBytesStack`. The functions call each other with values and shared references, also recursively. |

`c.covers k g` is a function with a Boolean result. It computes the question
and runs `MixedReceipt.replaySource` on the bytes of `c`. `k` is a checker whose
Core functions are the audited ones. `Settled k p g` means that some
certificate covers `g`, or that a Lean proof of `g.Valid p` is given. So a
function may have certificates for some obligations and Lean proofs for others.

The other premises are those of [data_goal.md](data_goal.md):
`decode bytes = some p`, `accepts p = true`, `p.fns[fid]? = some f`,
`f.body = some code`, `goals p f = some gs`, `Admissible`, `Requires`, and
`f.mayDiverge = false` for termination. In the last three rows no premise mentions
validity, reached stores or the outcome of a run.

No theorem assumes that identities are distinct. `question` checks it, and
`distinct` states what the check gives. A raw term of this fragment binds no
variable, so the identities of the binders are the only ones that could repeat.
The compiler has the same check for all goals (`Goal::repeats_identity`).

The identities, the selected hypotheses, the depth and the fuel are choices of
the certificate. They are not trusted. A wrong choice only makes the replay fail.
The same holds for the name and the digests in the certificate. The theorems
do not use them. A certificate that was made for another goal is good
evidence if the checker accepts it for this one.

All proofs use at most `propext`, `Classical.choice` and `Quot.sound`.

## Direct and bounds evidence in the same run

[DataCertBounds](DataCertBounds.lean) adds `Bounds.covers`. Each evidence
item chooses the existing direct replay or a bounds replay. Both regenerate
the question from the original obligation and check the selector in the
serialized certificate. For `bounds`, the checker must first establish the
claim by interval inference. Only then can the constant matrix `[[-1]]` and
the supplied weights pass the audited Core checker.

* Without a selected fact, [RawBounds](../NativeProof/RawBounds.lean)
  checks comparisons and conjunctions, starting with unknown variable ranges.
* With a selected fact, [RawBoundFacts](../NativeProof/RawBoundFacts.lean)
  checks one comparison using `0 ≤ x` or `x ≥ 0` at the given index in the
  retained premises. The variable must be a declared integer. `slot_true`
  proves that the comparison still holds at the extra evaluation depth used
  by the premise checker.

`Bounds.certified` proves validity of the original obligation.
`Bounds.run` and `Bounds.total` transfer a full list of these certificates
to the run and termination theorems above. [DataPackageBounds](DataPackageBounds.lean)
instantiates the package checker with the same replay. `Package.boundsRow`
proves that its row check equals `Bounds.coversAll` and
`Package.boundsCorrect` proves correctness for the decoded package.

[DataCertBoundCases](DataCertBoundCases.lean) uses canonical test certificates
and the checker from `DataCertSteps`. The kernel checks `0 ≤ x % 8 < 8`
for every integer and `0 ≤ x / 3` using either form of the nonnegative
premise. It rejects the stricter upper bound 7, an absent, misplaced,
out-of-range or reversed premise, a zero weight, insufficient depth,
empty evidence bytes and a missing certificate. The identifiers and digests
are fixture data. These examples add no measured release receipts to the
direct-only comparison below.

[ProductBounds](ProductBounds.lean) also processes several integer premises
in order. An equality or non-strict inequality can narrow a variable on
either side. The proof maintains containment of the original assignment at
each update. This check applies to both `bounds` receipts from `product`,
for the third invariant at entry and the overflow check at site 7.
[The replay](product_bounds.sh) checked the two files from a fresh native
proof report. The kernel checked the generated questions and certificates.
The evaluator compared the questions with those regenerated from Core.
Four changes per receipt and six archive changes were refused.

Use one Kamotsu for the audit tools and a source tree whose
`target/release` holds the toolchain built from it. `product` selects
`makoto-linear/3`. The driver builds the observer of the replay from the same
tree, and requires that the lock names the digest of its sources. To compare
with an existing archive, use its exact producing toolchain. The archives of
the Rust compiler need the driver of their own revision.

```sh
export KAMOTSU="$PWD/target/makoto/bin/kamotsu"
export MAKOTO_SEED="$PWD/target/toolchain/makoto-seed"
compiler=$(mktemp -d)
git archive HEAD | tar -x -C "$compiler"
sh "$compiler/toolchain/driver/build.sh" "$MAKOTO_SEED" "$compiler/target/release"
bash formal/lean/audit/S1/product_bounds.sh --historical-kernel \
    --compiler "$compiler" --work /tmp/product-fresh
bash formal/lean/audit/S1/product_bounds.sh --historical-kernel \
    --archive /tmp/product-fresh --work /tmp/product-again
```

Both drivers compare the archived checker with the audited Core digest
in the checkout by default. `--historical-kernel` explicitly selects
both the profile-3 digest in `kernel.rs` and the matching Lean modules
under `audit/NativeProof` at Git revision `d049ba5e`. The current kernel
and its Lean model contain different guards. Reusing a compiled Lean
module requires unchanged sources for the module and all its imports.

This route uses `prove --native-proofs` and requires no linker for the product
package. The process host builds the [Makoto proof generator](../../../native/s1_product/src/product.mkt)
with the local Kamotsu and uses a separately checked kernel declaration.
The [matrix check](../../../native/s1_product/src/matrix.mkt) reconstructs
each host call from the signed coefficients and weights. It retains all
rows in the generated proof and passes only selected rows to the kernel.

During the port, a fresh proof report and an independently verified
Ofuda release of the fixture agreed on all 39 shared archive files.
Both produced identical Lean source for each of the three stages. The
locked rebuild also reproduced the release binary, Ofuda and 18 receipts.
With the historical kernel and the same dependency cache, both the
native and original drivers produced identical 21,089-byte bounds
reports. Lean and leanchecker accepted the proof, the audit checked
95 declarations, and execution rejected four mutations at each of
indices 2 and 14. These comparisons cover the fixtures generated during the port. They
do not authenticate any earlier archive.

## Replay all 18 product receipts

Use the same archive for the [four loop receipts](../../../native/s1_product/templates/replay.item.lean.in)
and the [complete package](../../../native/s1_product/templates/package.lean.in).
Run the following commands
from the same source tree with Lean 4.30.0 and `leanchecker` on the path.
Each `--work` directory must be new. The two stages can run independently.
Omit `--reuse` to rebuild dependencies. Supply only trusted directories
from earlier checks when reusing compiled modules.

```sh
bash formal/lean/audit/S1/product_bounds.sh --historical-kernel --stage replay \
  --archive /tmp/product-fresh --work /tmp/product-rules \
  --reuse /tmp/product-fresh/lean --jobs 1
bash formal/lean/audit/S1/product_bounds.sh --historical-kernel --stage package \
  --archive /tmp/product-fresh --work /tmp/product-package \
  --reuse /tmp/product-fresh/lean --reuse /tmp/product-rules --jobs 1
```

The larger arithmetic reductions run in separate processes with a
12,800 MB Lean memory limit. Increase `--jobs` only if several such
processes can run together. Each stage records its input digests,
theorem audit and results in `report.json` under its work directory.

| Selector | Receipt indices, starting at zero | What the replay checks |
| --- | --- | --- |
| `direct` | 0, 1, 3, 4, 6, 7, 8, 10, 11, 13, 15, 16 | Regenerated affine branches, stopping when two inequalities contradict each other |
| `bounds` | 2, 14 | Initial product invariant and the overflow check at site 7 |
| `sliced` | 9, 17 | Entry to the inner loop and the postcondition after the outer loop exits |
| `cases` | 5 | Preservation of the outer invariant, with one polynomial component |
| `polynomial` | 12 | Preservation of the inner invariant after both increments |

[The loop rules](ProductRules.lean) check the claim, the operand
identities and the required premises of the raw question. For instance,
the outer invariant uses the inner loop's false guard and upper bound
to establish equality at exit. [The equations](ProductEquations.lean)
relate each sign of a failed equality to the rows used by the arithmetic
checker. [Replay](ProductReplay.lean) checks canonical receipt bytes
and compares the call arguments built from each full archived branch
with those from its nonzero rows. Rows with zero weight contribute no
cells to that call. The generated `ProductArchive.lean` proves the four
raw questions and all four receipt verdicts in the Lean kernel. The
separate bounds driver proves the other two specialized verdicts.

[The package theorem](ProductPackage.lean) applies
[`Package.correct`](DataPackage.lean) to all five selectors. In the
generated `ProductTable.lean`, `ifAccepted` specializes the implication to
the archived Core and table. Success identifies the decoded program
uniquely and gives [the S1 safety and termination guarantees](data_package.md)
for admissible inputs satisfying the preconditions, for each interpretation
of the specification functions. The [evaluator](ProductPackageVM.lean)
ran `Package.verify` on seven function rows and matched all 18 unfiltered
questions with Ukehi. It rejected nine changes to Core, the table,
the receipt bytes, the identity or the selector. The loop replay also
rejected eight changes per receipt, including missing premises and
changed active rows.

The full table's success is an executable observation. The kernel checks
the implication from success. The four loop rules cover these specific
forms of invariants, guards and assignments. General selector lowering,
equivalence to the production verifier and execution of a Windows image
remain outside this check.

## The fragment

A question exists for these forms:

* variables of the machine integers, `MathInt` and `Bool`;
* integer literals that fit in a signed integer of 128 bits, `true`, `false`,
  `True`, `False` and the literal of `Unit`;
* `+`, `-`, `*`, `/`, `%`, `Int.tdiv`, `Int.tmod`, negation and powers of two.
  Division by zero and negative remainders have the same exact meaning on both
  sides, that of Lean;
* the bitwise functions of the prelude;
* comparisons of integers, and `=` and `≠` between two data values of one kind;
* the connectives, `decide`, `toBool`, `not` on `Bool`, and conditional
  expressions with data in both branches.

The answer is `none` for quantifiers, structs, arrays, options and every
other aggregate, for wider literals, for the forms of the next section, for equal
identities, for more than 4096 binders, and for terms deeper than `d`.

A question may still have no accepted certificate. The replay also limits the
size of a goal, for example to 64 variables in use and 128 hypotheses. The
direct route reads linear arithmetic only. The replay in Lean stops at a
nonlinear hypothesis, so `keep` leaves such hypotheses out. This is sound by
`transfers`.

## Where the languages differ

Four forms are refused because their meanings differ. Each has a theorem in
[DataCertRun](DataCertRun.lean) with an example and with the refusal.

* `eqDiffers`: `True = False`, as an equality of two formulas, holds as a `Term`
  and is false as a raw term. A `Term` compares the values, and a formula
  has only one value. The raw language compares the truth of both sides.
* `iteDiffers`: `if True then True else True` as a formula does not hold as a
  `Term` and is true as a raw term.
* `unitDiffers`: for a variable `u` of type `Unit`, `u = ()` holds as a `Term`. The
  checker has no value for `u`, so the raw term is not true. Such a variable may be
  declared when no term uses it.
* `wideDiffers`: `2^127` equals itself as a `Term`. It does not fit in a signed
  integer of 128 bits, so it has no raw value.

None of the 28491 obligations in the comparison of [data_goal.md](data_goal.md)
contains one of the first three forms.

## The instance

`twice(n)` adds 2 in a loop, for `n` from 0 to 1000, and promises `2 * n`. The
compiler releases it with the native profile. It has ten obligations, one of
them for termination. All ten certificates have the selector `direct`.

These facts are Lean theorems, checked by the kernel on the released data:

| Theorem | Statement |
| --- | --- |
| `decoded` in [DataCertDecode](DataCertDecode.lean) | The bytes of the Core file decode to `program`. |
| `accepted` in [DataCertAsked](DataCertAsked.lean) | The static checker accepts `program`. |
| `asked` | The questions of `goals program twice` are the ten raw goals in `DataCertSteps`, in order and with the same identities. |
| `call0_0` to `call9_1` in [DataCertCalls](DataCertCalls.lean) and [DataCertMoves](DataCertMoves.lean) | The Core of the checker returns `true` on each matrix with the released weights. |
| `good0` to `good9` | The question gives these matrices. |
| `doubles` in [DataCertInstance](DataCertInstance.lean) | If ten files spell the ten certificates of one release, then for each `n` from 0 to 1000 there is a number of steps from which every run of the Core file returns `2 * n`. |
| `spelled0` to `spelled9` and `released` in the generated module `DataCertEvidence` | The ten files of this release spell the certificates. |
| `runs` in the same module | The conclusion of `doubles` without a premise about files. |
| `sameChecker` in the generated module `DataCertMatched` | The four functions of the checker are those of the Core that the compiler embeds. |

[DataCertSteps](DataCertSteps.lean) holds the data: the bytes of the Core, the
raw goals that Ukehi gave to its checker, the matrices and the weights. The driver
writes this file and the two modules with the calls again from a new release and
requires equality. So it is a
finite check, and no proof, that the data come from the compiler. The digest of a
release depends on every source file of the compiler. For this reason the
certificate files are not stored here. The driver writes `DataCertEvidence` for the
compiler that it builds.

The kernel cannot unfold the sort of the columns in the original checker.
[DataCertQuick](DataCertQuick.lean) replaces it by a structural sort, and
`sameRows` proves that the matrices are the same.

## What is only tested

These are finite checks by a program.

* The data in `DataCertSteps` are those of the release.
* The driver follows the release from the Ofuda to the raw goals: the digest of the
  sources, the Core, the text of each statement, the digests of the goals, the base,
  the certificate files and the arguments of each call.
* [DataCertVM](DataCertVM.lean) compares the questions with the raw goals of
  Ukehi and evaluates `covers` with compiled Lean:

| Function | Obligations | Equal goals | Selector `direct` | Accepted |
| --- | --- | --- | --- | --- |
| `twice` | 10 | 10 | 10 | 10 |
| `product` of [DataGoalInstance](DataGoalInstance.lean), from source text | 18 | 18 | 12 | 12 |
| `bump`, `twice` and `down`, which call each other and themselves | 12 | 12 | 12 | 12 |

  The other six certificates of `product` have the selectors `bounds` (2),
  `sliced` (2), `cases` (1) and `polynomial` (1). The separate
  [package replay](#replay-all-18-product-receipts) covers all six.
  `productValid` proves all obligations in Lean for the program of that module,
  which the production builders write and not the front end. For the third package
  the program also evaluates the static check for calls and `layered`. So all
  premises of
  `certificatesStackTotal` about the program were computed for this release, by
  compiled Lean and not by the kernel.
  The compiler ends a branch early when two of its inequalities contradict each
  other. The weights fit only the matrices with the same stops. The program
  computes this rule again and passes it as `hints` of the certificate. Without it
  the certificate for the decrease of the measure of `down` is refused. The
  theorems hold for all `hints`.
* Of the 28491 obligations of [data_goal.md](data_goal.md), 9528 have a
  question. The other 18963 are refused: 16096 for the type of a variable, 2243
  for a wide literal, 534 for depth or kind, 16 for an aggregate, and 74 for
  more than one of the last three reasons. Whether a certificate exists for a
  question was not tested there.

## Controls

* Thirty-one changes to the translation, to a statement, or to the data must fail at
  a named theorem. They include an equality or a conditional of formulas,
  swapped operands, the wrong division, an unknown variable, a wide literal, a
  `Unit` variable, equal identities, a wrong kind, the claim as a premise, a
  replay whose answer is ignored, a missing certificate, also of a called
  function, a missing premise of the main theorems, another matrix, another
  weight, another goal, another program and another result.
* Another certificate file and another base must fail at `spelled0`.
* The program refuses a changed weight, exchanged files and a longer file, and
  it reports a changed goal.
* The comparison with the Ofuda refuses eight changed files, among them a
  changed source of the compiler and a changed checker.
* The compiler leaves exactly the false obligation open in three functions:
  `twice` and `product` with a false postcondition, and `next` of
  [DataGoalInstance](DataGoalInstance.lean), whose overflow obligation is not
  valid.
* `--archive` refuses a changed source.

## Trusted

* The kernel of Lean and `leanchecker`
* `machine`, the Lean model of a run, and `Requires` and `Promises` as the
  meaning of contracts
* The programs that perform the finite checks: the driver, the compiled Lean
  and the exporter of the compiler

The verdict of the compiler's own checker is not trusted. The theorems use the
run of the checker in Lean.

## Not covered

* Bounds inference beyond the supported integer comparisons and interval
  operations, and other selectors such as `sparse`, `sliced`, `cases`,
  `polynomial` and `contextual`. These obligations still need a Lean proof.
* That Ukehi equals `goals` for every program. The equality of the raw goals is
  proved for `twice` and tested for the other two packages.
* That a certificate exists for each valid obligation
* Everything that [data_goal.md](data_goal.md) leaves out, among it slices,
  vectors and ghost code. Obligations about data structures and quantifiers have
  no question and need a Lean proof.
* The front end and the generated machine code. The theorem starts at the Core
  file.
* A signed review. The driver releases with `--unreviewed`, the option for a local
  rehearsal. It changes no goal and no certificate.

## Reproduction

Run [the package audit](data_package.md) for the mixed replay, the bounds regressions and the
package theorem.

```
sh formal/lean/audit/S1/data_package.sh --work NEW-DIRECTORY
```

The original direct-only release audit has a separate pinned report.
Lean 4.30.0 and `leanchecker` must be on the path. The compiler of a new run is
built with `MAKOTO_SEED` from the sources in this repository, or in the folder
after `--source`. The report pins each source file of the compiler.

```
bash formal/lean/audit/S1/data_cert.sh --historical-kernel \
    --source MATCHING-PROFILE-3-SOURCE --work NEW-FOLDER
bash formal/lean/audit/S1/data_cert.sh --historical-kernel \
    --source MATCHING-PROFILE-3-SOURCE --archive NEW-FOLDER
```

The Makoto [archive reader](../../../native/s1_data/README.md) hashes
the original driver from Git revision `d049ba5e` as required by the
published report. The old driver is never executed. The
original report additionally requires its exact compiler and Lean
sources, which were those of the Rust compiler. Check it with the driver of
its own revision. A changed snapshot, and each run of the Makoto compiler, can be
exercised with `--work`, but the final digest check refuses the result until a
reviewed report is pinned.

The first command builds the compiler from a copy of the sources, releases the
packages, compiles every Lean module with warnings as errors, replays them with
`leanchecker`, runs the comparisons and the controls, and requires the pinned
report. `--jobs` sets the number of parallel Lean processes. Each of them can
need 7 GB of memory. `--tools FOLDER/source` uses the binaries of an earlier run
again. The release still has to name the
digest of the present sources. The second command checks a finished folder
without the compiler or Lean. If the data of a release change, `--data NEW-FOLDER` writes
the three data modules again from that run.
