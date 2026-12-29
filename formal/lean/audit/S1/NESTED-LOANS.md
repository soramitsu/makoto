# Nested mutable loans in the S1 execution model

The [audit](nested_loans.sh) connects the Core projection syntax, the
existing reference argument semantics and the S1 call rule. It handles
arbitrarily many shared and exclusive loans over arbitrarily many roots.
Paths can contain any finite succession of struct fields and dynamic
array, slice or vector indices, followed by an optional half-open range.
A path may also designate the entire root. Ranges are terminal in
[the Core view semantics](Values.lean).

## Reproduction on Apple ARM64

Use a frozen checkout, a private Cargo target directory, the locked
offline Cargo dependencies, Bash, jq and Lean 4.30.0 with `leanchecker`
on the search path. Run from the repository root.

```sh
set -eu
export RUSTUP_TOOLCHAIN=1.94.1
export CARGO_BUILD_JOBS=2
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo build --locked --offline --release -p kamotsu -p makotoc
export PATH="$CARGO_TARGET_DIR/release:$PATH"
export ELAN_TOOLCHAIN="$(cat formal/lean/lean-toolchain)"
tool="$CARGO_TARGET_DIR/release/kamotsu"
shasum -a 256 "$tool"
bash formal/lean/audit/S1/nested_loans.sh --release --jobs 2 --kamotsu "$tool"
```

The [Makoto observer](nested_loan/observer/src/main.mkt) reconstructs
each source and emits the Lean fixtures and claims. The
[production driver](../../../native/s1_production/src/nested.mkt)
assembles the modules, selects coverage records and expands the
[reviewed proof inventory](nested_loan/observer/audit.json). The shell
adapter builds both tools in temporary directories and runs the Rust
observer, Lean and leanchecker. To reuse a prebuilt observer, set
`S1_LOAN_OBSERVER` as in the [ranked calls audit](nested_loan/BORROW-CHAIN.md).

The earlier standalone run used compiler SHA-256
`a2b1a5f52095987a7cd8f4d83dce19043935ff35e9a21833552f280d31372b3f`.
The [combined audit](nested_loan/PROGRAM.md) repeated the checks with
`397fa13b7835d1847ee53d1553a181b15cdf76d772ef35d3f4295d0febeae3c3`
for the field-slice results below.
The script copies the specified executable into a private directory,
makes it read-only and rechecks its hash. Native search, release, locked
rebuild and verification run with Lean and elan outside the tool path
and the evidence cache disabled. The separate Lean audit rechecks each
module with `leanchecker` and inspects the transitive assumptions of
**134 conclusions**. Its allowlist is `propext`, `Classical.choice` and
`Quot.sound`. Omitting `--kamotsu` skips native package checks.

## What the proof establishes

1. [Path resolution](NestedLoanViews.lean) follows the existing
   `descend` operation through the actual `Proj` list. It records the
   value of each index slot, the nominal struct id and the capacities of
   vector ancestors. [Separation](NestedLoanPaths.lean) follows from the
   Core loan comparison, including the case where different index slots
   contain the same number. The snapshot's stability check protects the
   slots used by every path.
2. [Replacement](NestedLoanWrites.lean) re-reads each ancestor from the
   current root. The proof uses the [single-level interval lemmas](LoanWrites.lean)
   at the first differing child. Disjoint edits commute and each retains
   the other's selected subtree. An empty range at the end is supported.
   Coercing a whole vector to a slice restores its original capacity.
3. After a successful snapshot, the [batch theorem](NestedLoanBatch.lean)
   takes only supported paths and readable replies of the right size
   for exclusive formals. A shared argument needs no reply. Every
   permutation of the actual `Loans.restore` operations succeeds with the
   same complete frame. A subsequent read observes each mutable reply
   and each shared entry value. Dynamic addresses outside all exclusive
   writes keep their initial values.
4. The [mixed call theorem](NestedLoanFinish.lean) also covers operands
   consumed during staging and the optional return slot. The
   [typed refinement](NestedLoanTyped.lean) checks field positions in
   the nominal type table and connects caller and callee locals using
   [the projection typing rules](NestedLoanTypes.lean). It proves argument
   types at entry and preservation of every present, declared caller
   value, including the result. It requires appropriately typed callee
   replies and a result of the declared type.
5. [The call proof](NestedLoanCall.lean) starts from `Mixed.Ready`. It
   derives a successful setup, including the actual seed produced by
   staging. Under the callee precondition, required rank decrease,
   typed reply contract and `AllGoals`, it derives the weakest
   precondition and the execution result using `wp_call` and
   `call_sound`. A finite execution satisfies its safety condition
   and either reaches the model's cut or returns the specified caller
   frame. The cut alternative remains part of the existing S1 semantics.

The [closed controls](NestedLoanControls.lean) include a vector of
records with two vector fields. The run preserves all three capacities,
keeps a shared element unchanged, consumes a moved argument and installs a
result. Negative checks cover equal indices in different slots, a prefix
alias, a mutable index slot, reversed and nonterminal ranges, malformed
slice lengths, missing or vacant replies, a wrong scalar type and a
value outside the declared integer range. An erased write can accept the
wrong scalar type. This is why the type hypotheses matter.

## Five checked Core programs

The driver derives four variants from [one source](nested_loan/main.mkt).
The observer validates each program and enumerates the original rules-2
goals. Before inserting any statement in Lean it checks the pinned
canonical inventory, the exact [generated declarations](nested_loan/Definitions.lean.inc)
and the digest of every statement. Lean re-encodes the complete Core JSON
tree and decodes the program. The [fixture proof](NestedLoanFixture.lean)
checks the projected setup and helper instructions. The [typing proof](NestedLoanFixtureTypes.lean)
uses the decoded struct and local tables. Both successful model runs
cover arbitrary values of the fourteen input bytes and all orders of the
four loan write-backs.

| Variant | Core bytes | Native replay | Independent Lean results | Execution |
| --- | ---: | ---: | --- | --- |
| Baseline | 5,836 | 6/6 | 6 proved | Writes element 2 and the right flag |
| Overlap | 5,836 | 5/6 | 5 proved, 1 refuted | Snapshot rejects element 1 inside 0..2 |
| PastEnd | 5,836 | 5/6 | 5 proved, 1 refuted | Bounds check rejects index 6 |
| Copy | 7,621 | 10/10 | 10 proved | Also copies the first shared byte into the nested mutable range |
| Empty | 7,621 | 9/10 | 9 proved, 1 refuted | Setup succeeds and the helper rejects the empty range |

Across the five inventories Lean proves 35 original statements and
supplies three counterexamples. The refuted statements are
`main::fan#s3.disjoint.1` in Overlap, `main::fan#s1.bounds.1` in PastEnd
and `main::fan#s3.precondition.1` in Empty. The native verifier accepts
the six Baseline and ten Copy receipts under `makoto-linear/4`. Locked
rebuilds reproduce both releases. Each of the three false programs fails
release with just its refuted statement open. A separate source control attempts to pass two
ranges to fixed-array formals. The compiler rejects both with `E0654`.

### Native field slices

The Copy program has Core SHA-256
`e15a05771bcb2907b600af6ab6f1f3ce6705975a79d5450cde8abf0570e8709b`.
Two of its preconditions concern the lengths of nested slices.

| Obligation | Slice expression | Goal SHA-256 |
| --- | --- | --- |
| `main::fan#s3.precondition.1` | `list_slice x0_p.f_left.f_bytes t0_0 t1_0` | `5078305437c927aecf3883ae6ccfb81a2447dc170dc5a070d46961300e552cc0` |
| `main::fan#s3.precondition.2` | `list_slice x0_p.f_right.f_bytes t3_0 t4_0` | `0a05a285fe1408a41ea40a96394b555bcc5591701a3b03d21bc940e97ee1ebcb` |

Both source arrays have length six. The original premises set both
windows to 0..2. Unfolding `Makoto.Seq.len` and `Makoto.V2.list_slice`
allows Lean to prove strict positivity. The
[field rule](../../../../crates/kamotsu/src/native_proof/linear4/field_slice.rs)
checks the path through the declared record types and finds an
unconditional length equality on the exact field. The
[independent audit](../NativeProof/FIELD-SLICES.md) checks the
released arithmetic evidence for each original statement. The Empty
control supplies an empty left slice. Its right precondition still
verifies, so the remaining failure identifies the invalid side.

## Scope

The general proof assumes a successful checked setup or the individual
`Mixed.Ready` conditions. It does not infer the callee contract or a
program-wide `AllGoals` proof from arbitrary production receipts. The
typed fragment covers struct fields, machine scalar types, fixed arrays,
slices and vectors. Enum payloads, dereferences, arbitrary resource
ownership, concurrency, nonlocal control flow in the concrete fixture,
and correspondence to the native runtime remain outside this audit.
