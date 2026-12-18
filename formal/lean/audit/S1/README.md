# Core 0.2 execution and rules 2

[Package.sound](Package.lean) proves `AllGoals core → Correct core` for
finite tables of interpreted functions and contracts. [Release.lean](Release.lean)
specializes this theorem to actual serialized Core for one checked addition
family. The general byte decoder and correspondence with all production
obligations remain open. This is a maintainer audit. It does not raise the
assurance stage of a release.

## Reproduce

Use the pinned Rust and Lean versions from the repository, Python 3.11 or
newer and the native Linux release tools from the `linked-service-proofs`
job. Run from the repository root in a frozen source tree with its own
Cargo target directory.

```sh
export RUSTUP_TOOLCHAIN=1.94.1 KAMOTSU_EVIDENCE_CACHE=off LEAN_NUM_THREADS=2
cargo fetch --locked
cargo build --release --locked --offline -p kamotsu
python3 -B formal/lean/tests/check_tokens.py
python3 -B formal/lean/audit/S1/check.py --release --controls --kamotsu target/release/kamotsu
```

`--release` selects the Rust build for the observer. Without `--kamotsu`,
the command still observes the compiler and runs the Lean checks, but skips
native releases. Without `--controls`, it observes only the original fixture.
The script builds all Lean modules in a new temporary directory, replays each
with `leanchecker` and audits the transitive dependencies of the named
conclusions. The allowed foundations are `propext`, `Classical.choice` and
`Quot.sound`. No installed Makoto compiler depends on this audit.

## Proof structure

* [Control](Control.lean) defines execution independently of the conditions
  being proved. A finite prefix may stop inside an unbounded computation.
  It retains every reached assertion and invariant. [Rules](Rules.lean)
  and [Soundness](Soundness.lean) prove safety for all such observations.
  Total functions additionally have a well-founded termination tree covering
  every successor and at least one complete return. Recursive calls and
  loops use separate orders. The proof has no fuel cutoff.
* [Generator](Generator.lean) emits a finite list of guarded predicates and
  a relation to fresh output states. `Forward.exact_wp` proves equivalence to
  the structural verification condition for every command and continuation.
  [Join](Join.lean) and [Cuts](Cuts.lean) justify version allocation, guarded
  branch facts, unaffected locals, loop initialization and pre-head reasoning.
  They require the incoming edges, their guards and the modified-local masks.
  [Examples](Examples.lean) includes nondecreasing recursion, nested exits and
  a bad assertion before divergence.
* [Expressions](Expressions.lean) relates typed expression domains to unique
  evaluations. [Defined](Defined.lean) checks ordered clauses and arbitrary
  well-formed outcomes. [Ghost](Ghost.lean) checks scoped proofs, guarded
  quantifiers and an empty ledger. [Refinement](Refinement.lean) checks
  implementation requirements and trait guarantees and proves publication
  preserves correctness. Operators, domains and prior lemma proofs are
  supplied at the interpreted level.
* [Words](Words.lean), [Values](Values.lean), [Instructions](Instructions.lean)
  and [Switch](Switch.lean) cover local execution, first-match binding and
  moves. [Loans](Loans.lean) checks snapshots and ordered write-backs,
  including two disjoint terminal ranges. [Heap](Heap.lean) models 17
  non-environment operations. Eleven have declarations in
  `std/intrinsics.spec.mkt`. [Allocations](Allocations.lean) connects
  reservation and append to the control proof for every oracle stream.
* [Tasks](Tasks.lean) defines the task and cell tables and scheduling relation.
  [Stacks](Stacks.lean) proves safety for arbitrary interleavings of
  resumable calls, branches and loops under a compatible primitive driver.
  The entry postcondition retains its original input. A join can use the
  worker result type and refinement. [Locks](Locks.lean) covers a total
  callee under a mutex and wrapping atomic addition. [Spawn](Spawn.lean)
  proves both allocation outcomes reachable and excludes other results.
  Progress needs valid handles and a nonwaiting action. No fairness or
  termination guarantee applies to the scheduler.
* [Package](Package.lean) enumerates each callable index once. The table
  carries proofs of index coverage and agreement between body contracts
  and declarations. The theorem yields declaration safety, correctness of
  execution under implementation and trait contracts, and scheduled safety.

## Connection to one real package

[production.rs](production.rs) observes the checked program, its canonical
bytes, and every raw obligation and emitted statement. Binder occurrences
are indexed by position. [Production](Production.lean) recovers the two
operand slots and bound and checks the whole declaration and statement
shape, apart from source spans. The spans still contribute to the original
bytes. [CoreBytes](../../../native/windows/CoreBytes.lean) proves uniqueness
of the projection. [Interpreted](Interpreted.lean), [Addition](Addition.lean)
and [Table](Table.lean) connect the raw terms to expression evaluation,
actual frame execution, and the package generator. [Scheduled](Scheduled.lean)
constructs a terminating schedule and proves the only possible return.
The proof ranges over every admitted pair of unsigned 32-bit inputs.

| Source observed with controls | Native result | Independent check |
| --- | --- | --- |
| `x + y`, bound 4294967295 | 8/8 | Correct and terminating |
| `y + x`, same bound | 8/8 | Correct and terminating |
| `x + x`, same bound | 6/8 | Overflow and false result |
| `x + y`, bound 4294967296 | 7/8 | Overflow |

The eight obligations are the symbolic overflow and postcondition checks
and six obligations from the positive and negative examples. Both successful
cases build twice in fresh package copies using one immutable tool. The
second build uses the first lock. Each independent verification runs with
the evidence cache disabled and Lean off the tool path. The script compares
the full lock and publication bytes. Both failures must report the exact
open obligation IDs and leave no release. Changed inventories, hypotheses,
binders, clauses and extra functions also have rejection tests.

## Remaining boundary

[Inventory](inventory.py) detects changes to constructor names and contract
availability. Its counts measure vocabulary. Semantic correspondence still
requires the validator's typing, ownership and effect checks, an extraction
of arbitrary Core and specification syntax, a proof relating the actual Rust
version allocator, joins, loop masks and rule order to the model, and checks
for the remaining intrinsic and host adapters. The two environment heap
operations are outside the allocation model. Task handle discipline and
the full runtime synchronization surface also need a production bridge.
The Rust observer and release identity checks remain outside Lean. A change
in that boundary must be reflected in the [task list](../../../../docs/native-proof-tasks.md).
