# Regenerating the mixed counter obligations

[Goals.read](CounterGoals.lean) takes canonical Core bytes and a fuel
bound. It checks the [mixed program shape](COUNTER-EXECUTION.md), walks
all seven user declarations in table order, and computes each original
rule-2 proposition. Its inputs contain no Ukehi inventory, profile,
proof, branch matrix or release manifest.

* [Scope](CounterGoalScope.lean) uses the source and temporary names,
  maintains current values and fresh versions and resolves field paths.
  [Syntax](CounterGoalSyntax.lean) emits both the exact proposition and
  the syntax tree. Indices under a universal binder are offset by the
  final number of surrounding parameters.
* [Instructions](CounterGoalOps.lean) generate bounds, separation,
  call preconditions, postconditions and machine overflow checks.
  Calls use the actual caller operands, callee contracts and returned
  values. The selector depends on place type, earlier checks and aliases.
  A positive slice requirement selects field preparation. The earlier
  counter receipt reader also checks that the generated choice agrees
  with its supported labels.
* [Loops](CounterGoalLoops.lean) regenerate entry, back edge and
  termination claims. The generator forgets the modified slots at a
  loop header, carries the outer variant through an inner continue and
  merges the two inner exits with a fresh integer tag.
* [Emission](CounterGoalEmit.lean) adds the prelude and the type
  declarations regenerated from Core to compute each goal identity.
  The [Makoto driver](../../../native/s1_counter_proof) compares the resulting definitions,
  every syntax node, binders, carrier types, ordered statements,
  classes, IDs, digests, selectors and preparation flags against the
  archived production data. This includes every prior premise.

## Three distinct checks

[Goals.sound](CounterGoalPacket.lean) proves that a successful replay
yields a unique Core projection, the mixed S1 execution result, the
ordered generated goals and a matching authenticated release. At each
ordinal, the decoded certificate agrees with the generated selector
and preparation. The replay refutes the supplied signed rows under all
integer assignments of the recorded width. Only numeric matrices are
external to this theorem. The driver computes them with
[the independent Makoto reader](../../../native/s1_counter_matrix/src/reader.mkt) from the generated statement,
class and selector before comparing all signed entries with the
production observations.

For a separate check of what the statements mean, the driver creates
`CounterOriginal.lean` from the regenerated statements and shared
definition block. It imports the pinned rules-2 list operations and
proves each exact proposition with the same tactic sequence. These
proofs use substitution, list simplification and integer arithmetic.
They include all quantifiers and the original slice claims before
preparation. They do not use native evidence, selected rows or the
mixed execution theorem. An additional theorem refutes a reversed
bound by a one-element example with zero data.

| Package | Statements | Direct | Bounds | Congruence | Prepared among direct | Branches |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| combined | 24 | 17 | 5 | 2 | 2 | 31 |
| nested | 27 | 20 | 5 | 2 | 2 | 34 |
| canonical/release | 29 | 22 | 5 | 2 | 2 | 37 |
| Total | 80 | 59 | 15 | 6 | 6 | 102 |

The [executable replay](CounterGoalReplay.lean) checks both evidence
file orders. It rejects 59 structurally decoded Core edits and eight
alterations per package covering missing, reversed, zero and extra
matrices, missing evidence, malformed Ofuda, changed prelude and
exhausted fuel. A valid source rename changes exactly 6, 9 and 11
statements in the respective packages. Stale evidence fails even
when the old Core and its authenticated digest are retained and
only the newly generated goal texts are substituted.

## Reproduce

Set `KAMOTSU` to a compiler built from this checkout. Use the archive
comparison from the repository root to recompute
the dependencies, check all archived statements and proof sources
and independently lower the signed matrices again. This command
does not run Lean.

```sh
e=target/services-02
set -- --bundle "$e/qualification-sail-20261221/s1" \
  --parent "$e/qualification-inner-20261221/s1" \
  --loans "$e/qualification-effects-20261221/s1" \
  --boxes "$e/qualification-effects-20261221/boxes" \
  --agreement "$e/qualification-effects-20261221/agreement" \
  --integrated "$e/qualification-integrated-20261222/core" \
  --dispatch "$e/qualification-dispatch-20261221/s1" \
  --aggregates "$e/qualification-concrete-20261222/core" \
  --recognized "$e/qualification-retry-20261221/recognized-release" \
  --counters "$e/qualification-concrete-20261222/core-counters"
bash formal/lean/audit/S1/counter_goals.sh "$@" \
  --archive "$e/qualification-closure-20261222/core-goals"
```

For a fresh run, use Lean 4.30.0 with `leanchecker` on the path.
The driver rebuilds 284 parent modules, six new proof modules and
the generated original proposition module. It audits 51 and 162
theorem declarations and checks three transitive dependency sets.
An optional `--checked TREE` reuses the prior counter object tree
and trusts the objects after matching the regenerated source. The
recorded replay used that option with the freshly checked counter
tree. The regenerated inventories for matrix replay are in
`$work/replay/generated/{combined,nested,release}/inventory.json`.

```sh
work=$(mktemp -d)
bash formal/lean/audit/S1/counter_goals.sh "$@" \
  --jobs 2 --work "$work/replay"
```

The three releases give a finite production comparison. Direct
theorems establish the propositions for every valuation of their
binders in the imported logic. The proof of the reader concerns the
supported counter shape and the two S1 projections. General
correspondence between production Ukehi and this generator, correctness
of every lowering from syntax to signed rows, and S1 soundness for
arbitrary Core programs remain open.
