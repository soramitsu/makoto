# S1 box allocation inside blocks

[BoxOracle.Nested](DataBoxNested.lean) checks a call wherever a statement
can occur in an accepted single-frame body. It applies the same
[allocation rule](DataBoxOracleStep.lean) after ordinary statements, in
both arms of an `if`, in each `switch` arm, and in loop heads and bodies.
The checker uses the single-frame type and ownership rules, including
branch joins and the loop invariant computed by `Static.settle`.

[The step proof](DataBoxNestedStep.lean) relates the current block to
the actual window and checks the outgoing continuation for every oracle
answer. A step consumes at most one fresh identity. A repeated call can
allocate many more boxes than the number of source statements.
[The entry proof](DataBoxNestedEntry.lean) reserves one identity per
unit of evaluation fuel. The step and depth budgets remain separate.

For a canonical Core package with successful decoding, function lookup,
a checked body and admissible arguments, `Nested.fromBytes` establishes
`Full.Correct` on success and limits rejection to budget exhaustion or
a named language fault. This holds for arbitrary oracle, initial draw
index, budget and fuel. `Nested.owners` removes the unused supply. The
returned and retired identities together are a permutation of the
argument owners and exactly the fresh prefix issued by successful draws,
with no duplicates. A refused request still consumes one response and
retires the owners of its moved argument.

This result is for one activation. Its proof does not cover calls to
user functions, vector growth, task scheduling or physical allocator
behavior. The existing validator and external contract assumptions
[for allocation](data_box_oracle.md) remain in force.

## Reproduce

Use Lean 4.30.0 and a built `target/release/makotoc`. From the repository
root, set `S1_CACHE` to a matching successful [data_package.py](data_package.md)
proof directory, or let the first command build one.

~~~sh
set -eu
audit="$PWD/formal/lean/audit/S1"
work=$(mktemp -d)
if [ -z "${S1_CACHE:-}" ]; then
  S1_CACHE="$work/cache"
  python3 -B "$audit/data_package.py" --work "$S1_CACHE" --jobs 2
fi
sh "$audit/service.sh" data_box_nested --checked "$S1_CACHE" \
  --compiler "$PWD/target/release/makotoc" --work "$work/nested"
~~~

The [service planner](real_goals.md#shared-service-replay-driver) generates
the manifest. The [driver](service.sh) installs [the fixture](DataBoxNested.mkt)
in a new disposable package. It asks the compiler to prove and emit
canonical Core, matches trusted dependency sources, rebuilds the three
proof modules and checks their theorem dependencies. On the measured
run all seven native obligations replayed and the dependency audit
covered 95 theorem declarations.

[The observer](DataBoxNestedCases.lean) requires the three allocating
functions to be rejected by the prefix checker and accepted by the
nested checker. Its 21 successful runs include a skipped branch, every
pair of answers to a nested box request, and a loop issuing up to 25
draws from four top-level statements. Fourteen negative controls cover
missing permissions, malformed calls and declarations, invalid bytes
and arguments, plus depth, step and fuel exhaustion.
