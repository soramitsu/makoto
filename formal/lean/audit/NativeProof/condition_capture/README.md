# Direct-table condition observations

Run `bash condition_capture/test.sh` in `formal/lean/audit/NativeProof`
with a Kamotsu built from this checkout. The script builds in a temporary
directory unless `CONDITION_CAPTURE` names an executable.

For the complete checks use a direct-table history containing `process.c`,
`table_cases.json`, `payload_owners.json` and `arena.json`.

```sh
bash local_controls.sh --predicates --history "$history"
bash local_controls.sh --lookup --history "$history"
bash local_reports.sh --evaluation --history "$history" --observe
```

The C bridge in `local_guard_capture.py` runs each build and hands the
generated source and observed bytes to the Makoto readers. Every argument
after a native mode is a file path. The readers use compact JSON for the
decoded records and the original bytes for C source and observer lines.

* `program` wraps the append, replacement, erase and destructor conditions.
  `source-edits` tests two ways to duplicate each statement. `limits`
  checks the neighbors of each condition before separating the 902 guard,
  local and condition observations. `check-limits` derives 26 bounds and
  66 destructor tests from search results, selected buckets, header writes,
  guards and sampled descriptor words. `limit-edits` checks 368 deletions,
  operand changes and decision flips plus 22 placement and field changes.
* `caller` wraps the three atoms in the original short-circuit expression.
  `predicates` retains the position among all non-predicate records.
  `check-predicates` independently derives this position and the result
  from the decoded lookup and header tick. `predicate-edits` checks
  134 truth flips, ten edits around the comparison in call 16 and ten
  malformed fields. `repeat` generates a caller with a second empty test
  after a false result. `repeats` checks the corrected observation, rejects
  each of the 38 extra tests in isolation and retains the actual
  observations for the Lean evidence.

The separate lookup variants exercise the same bounds checker on changed
replacement tests. The report command compares all three live layouts
under ordinary C and ASan/UBSan with the plan derived from the history.
