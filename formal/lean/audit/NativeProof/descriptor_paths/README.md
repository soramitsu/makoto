# Project descriptor paths and scalar control from C

The [C reader](src/main.mkt) enters through the table test caller's
`main`. It reads seven generated helpers and three destructors from the
program, tracks descriptor fields through typed bindings and nested calls,
and records the source site and field of each copy. The [scalar
reader](src/control.mkt) follows the register assignments and guard results
for removal on a miss, insertion on a miss with either growth result,
replacement and removal on a hit. Their order fixes the five Lean path
indices.

The [tree builder](src/tree.mkt) merges the five traces. A guard can
split a path. Other statements at a shared prefix must agree. A missing
arm remains blocked, and repeated terminals fail. These checks describe
the pinned C subset and the inputs to the Lean checks. They do not prove
the generated program correct.

From `formal/lean` with a Kamotsu built from this checkout and an
[exported history](../payload_trace/README.md), run

```sh
a=audit/NativeProof
bash "$a/descriptor_paths/test.sh"
bash "$a/local_controls.sh" --assignments --history history --observe
bash "$a/local_controls.sh" --branches --history history --write guards.tsv
bash "$a/local_controls.sh" --branches --history history --check guards.tsv --observe
```

The independent [assignment checks](../assignment_cases/README.md)
generate 26 C edits and check each projection. The reader also projects
the original and [inverted branch](../branch_variants/README.md).
Together these produce 15 successful projections and 13 expected errors.
The checks cover 15 changed paths and two changed trees. Live comparison
uses all 262 guard decisions in each of six executions.
