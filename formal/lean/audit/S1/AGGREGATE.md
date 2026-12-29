# S1 execution for nested fixed arrays

[Extended.sound](Aggregate.lean) starts with acceptance of a raw package.
Canonical Core bytes identify a unique program. The checker uses the
decoded types to select the fixed aggregate, scalar or ownership rules
before checking witnesses. Failure stays on the selected path. The last
two paths retain [the prior declaration theorem](COMBINED.md).

For the aggregate path, all of the following hold.

* Every user declaration, including unused ones, has a procedure at the
  same ordinal. [The interface check](AggregateCoverage.lean) links its
  parameter slots and local types to Core. Inputs must contain exactly
  the formal slots, each well typed. [Each domain has a witness](AggregateInputs.lean).
  The theorem also executes `main::main` on the empty frame.
* For every such input the [sequence semantics](AggregateSemantics.lean)
  terminate. All runs satisfy their checks, return unit with the same
  output frame or stop at a finite cut. [Each cut completes](Aggregate.lean)
  to that output, including a cut within a child. Every allowed order of
  writeback agrees at every simulation fuel above the procedure rank.
  Any successful simulation agrees even with less fuel.
* [Store-only procedures](AggregateChains.lean) record each index check,
  byte write, readback and preservation of other slots. Calls use the
  [whole-root effect proof](LOAN-FORWARD.md). The checker synthesizes the
  ordered write scripts from earlier callees and checks them again
  against the graph. Neither the scripts nor intermediate frame facts
  are premises of the package theorem.

## From Core to the evidence store

[Field declarations](AggregateFields.lean) and the
[ordered bounds obligations](AggregateRows.lean) are regenerated from
the nominal type table, source names, actual paths and indexed
assignments. The checker tracks root versions and call-result aliases.
[The release ledger](AggregateLedger.lean) checks canonical Ofuda bytes,
S0 headers and counts, absence of assumptions, ordered IDs and classes,
a bijection with evidence keys and the tagged identities of Core,
definitions, prelude, goals, base and evidence. It makes no hash
injectivity assumption.

[The replay](AggregateReplay.lean) checks each unprepared profile-4
certificate against the regenerated row and its own identity. Bounds
and congruence use positive length hypotheses and oriented aliases
before the constant contradiction. Successive stores through one plain
array can instead use [full direct arithmetic](AggregateDirect.lean).
The matrix includes every earlier saved index, machine range,
successful comparison and update-length equality. Its arithmetic proof
works for any finite history and any assignment satisfying those
numeric premises. The static layout proof separately establishes the
actual runtime bound. The original direct weights run against those
multi-column rows.

[The independent syntax check](AggregateRaw.lean) also replays each
receipt using the raw binder list, claim and full hypotheses exported
by the production observer. The audit driver strips only the statement
string before the ASCII JSON parser and compares each regenerated
statement separately byte for byte. The package checker needs no
observer inventory or external matrix.

## Qualification

| Added release | Ordinary declarations | Receipts | Production selector |
| --- | ---: | ---: | --- |
| Flat | 2 | 3 | 1 bounds, 2 direct |
| Single | 2 | 1 | bounds |
| Pair | 2 | 3 | bounds |
| Deep | 2 | 3 | bounds |
| Forward | 6 | 3 | 2 bounds, 1 congruence |

[The Makoto reader](../../../native/s1_counter) compares all 5 generated definition blocks,
13 statements and 13 signed matrices with the archived production
observations. [The row controls](AggregateVM.lean) reject 35 package
edits, truncated or extended sequences, reordered multi-row receipts
and 78 row edits. These include canonical zero weights on both replays,
an index set to the width, stripped facts in each syntax and removal
of the ticket at its actual site.

[The full census](AggregateCensusVM.lean) checks 37 distinct Ofudas
and 37 distinct Core files in both evidence orders. It also rejects a
trailing zero byte and an empty Core for every package. The 34 accepted
releases contain 93 ordinary declarations and 193 receipt occurrences
with 165 distinct payloads. The three remaining mixed counter packages
contain 21 ordinary declarations and 80 receipts. In each, `put` has
source preconditions on slices that fail the aggregate interface.
[The structural rejection theorem](AggregateBoundary.lean) excludes
acceptance with any replacement evidence.

## Reproduction

Run from the repository root with `KAMOTSU` set to a compiler from
this checkout. [The proof driver](../../../native/s1_counter_proof)
checks the aggregate package inventory. The earlier forwarding receipt
audit still uses Python 3.12. A fresh proof replay requires Lean 4.30.0.
The archived comparison reconstructs the sources, prior release
inventories, matrices, controls and report identity without executing
Lean.

```sh
e=target/services-02
set -- --bundle "$e/qualification-sail-20261221/s1" \
  --parent "$e/qualification-inner-20261221/s1" \
  --loans "$e/qualification-effects-20261221/s1" \
  --boxes "$e/qualification-effects-20261221/boxes" \
  --agreement "$e/qualification-effects-20261221/agreement" \
  --integrated "$e/qualification-integrated-20261222/core" \
  --dispatch "$e/qualification-dispatch-20261221/s1"
bash formal/lean/audit/S1/aggregate.sh "$@" \
  --archive "$e/qualification-concrete-20261222/core"
```

For a fresh replay, use a new output directory. The driver checks 430
parent and 12 new modules with Lean and `leanchecker`, audits 141 theorem
declarations and checks six transitive dependency sets. Repeated
`--checked TREE` arguments can reuse parent objects after matching every
source. That faster mode trusts those objects. The qualification used
fresh parent replays in two separate trees.

```sh
work=$(mktemp -d)
bash formal/lean/audit/S1/aggregate.sh "$@" \
  --jobs 2 --work "$work/replay"
```

## Boundary

The aggregate language supports private unit procedures, fixed
byte arrays and fields of earlier nominal records, literal checked
stores and earlier-ranked whole-root mutable calls. It requires an
empty main. Call scripts update slot zero. The no-call fragment permits
multiple roots. Slices, vectors, dynamic indexing, non-unit returns
and general contracts in aggregate procedures remain outside this
checker. The formal semantics cover the accepted projections. General
equivalence with the production type checker, Ukehi generation and
interpreter on arbitrary Core remains open. None of these audits
changes the release stage.
