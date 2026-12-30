# Adaptive selector checks

Use Kamotsu and makotoc from this checkout. The first command runs the
existing circuit and CPU checks. With jq and gzip it also replays the
selector and all three batch schedules. When makotoc is on the path, the
test recompiles the benchmark's [mixed_kinds](../../../../crates/makoto-cgen/benchmarks/reconciliation/adaptive.mkt)
and compares its Core interpretation and seven changed terms with the
fixture. The second command adds Lean 4.30.0 and leanchecker replay of
four modules in a fresh directory.

```sh
sh formal/native/reconciliation/adaptive_checks/test.sh
CHECK_LEAN=1 sh formal/native/reconciliation/adaptive_checks/test.sh
```

## What is checked

The [Core interpreter](src/selector.mkt) reads the selector function in
slot 22 of the archived Core. It checks its input slice, the types and
mutability of all 17 locals, branch structure and loop. The only writes
by assignment are to the index and count. The seven controls change the
size gate, early return, trip count, second bounds check, byte comparison,
increment and threshold. Each changed term must differ from the original.
Lean checks the differences against the [independent program](../AdaptiveSelector.lean).

The [symbolic CPU](../batch_machine/README.md) executes the path from entry
through the sample, checks the flag and kind length comparison, bounds
and branch predicates, and exports the unsimplified X8 expression. The
[independent circuit](../symbolic_circuit) checks its sum. The
[Makoto reader](src/lanes.mkt) follows the bits of each packed register,
requires complete 64-bit additions, and checks the inversion, widening
and low-bit mask at each comparison. It tracks the byte offset through
the inversion of a packed register. Each of 256 adjacent pairs must occur
once. [Lean](../AdaptiveSelectorTree.lean) checks this permutation and
proves the normalized reduction computes the sample result.

The [fixture](selector.json.gz) contains compiled selector Core, four
families of independently projected helper expressions, and a graph
from the symbolic CPU running modeled SIMD instructions on 257
symbolic bytes. The test pins the original generated Lean source,
including the controls, and exercises all three instruction layouts.
It does not establish the identities of the measured releases. The
[archive audit](../README.md#run-the-residual-checks) checks the actual
images, Core and row evidence.

## Native interface

Run these commands from the reconciliation directory with
`adaptive_checks` on the path. The selector input is the complete
function object, with its statement wrappers. The release command emits
an array containing the Lean module, program term, reduction term and
control names. Use `selector-release` to omit the changed examples.

```sh
gzip -dc adaptive_checks/selector.json.gz > fixture.json
jq -cS '.selector' fixture.json > selector.json
jq -cS '.cpu' fixture.json > graph.json
adaptive_checks selector selector.json
adaptive_checks selector-controls selector.json
adaptive_checks reduction graph.json
adaptive_checks selector-proof selector.json graph.json adaptive_checks/AdaptiveSelectorRelease.lean.in
```

A graph is an array of rows in dependency order. The last node is X8.
Each row contains a numeric operation, bit width and three argument
slots. Unused slots are zero. Child indices always refer to earlier
rows.

| Tag | Operation | Arguments |
| --- | --- | --- |
| 0 | Kind byte | Input index |
| 1 | Literal | Value |
| 2 | Extract | Child, low bit |
| 3 | Concatenate | High child, low child |
| 4 | Bitwise OR | Two children |
| 5 | Add | Two children |
| 6 | Bitwise AND | Two children |
| 7 | Zero extension | Child |
| 8 | Bitwise complement | Child |
| 9 | Conditional | Condition, true child, false child |
| 10 | Equality | Two children |

`selector-layout` accepts the raw 989, 1,001 or 1,008 instruction words
in little-endian order. It returns the four cut positions and three
mutated words for the CPU to reject. `selector-batch` takes a schedule
and a JSON object mapping each release to its selector and row terms.
The [batch checker](src/selector_proof.mkt) compares the program terms
and hashes each helper expression. Leading and collected schedules
must also match every residual helper before reusing its proof.
