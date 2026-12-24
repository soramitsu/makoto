# Resumed recognizer replay

The [replay reader](loan_recognize_replay.py) checks a single interrupted
run of the [Core recognizer](loan_recognize.py). It uses the project
readers and the Python standard library. For an archived comparison,
set `bundle` to the Sail qualification's `s1` directory and `dispatch`
to the dispatch qualification's `s1` directory.

```sh
reader=formal/lean/audit/S1/loan_recognize_replay.py
python3.12 -OBS "$reader" --bundle "$bundle" --dispatch "$dispatch" \
  --archive "$out"
```

This regenerates 586 Lean sources and 1,048 direct project import edges,
checks reachability from `LoanRecognizeRefuse`, rules out cycles and
checks the following disjoint stages.

| Stage | Modules | Evidence |
| --- | ---: | --- |
| First run | 387 | Each retained object has an independent leanchecker record with its original digest and empty diagnostics. Every project dependency is in this group. |
| Resume | 192 | The completed build log and output map cover every remaining parent. Their diagnostics must match the earlier dispatch reports. |
| Acceptance | 7 | The new report must equal the pinned recognition report, including the theorem checks, dependency scans, VM controls and both Core input digests. |

The first run launched 388 checks. `BorrowCertStartGoal13` was launched
without a retained object and belongs to the resumed group. The VM
driver runs separately and is excluded from the 586 proof objects.

The offline comparison verifies the pinned report and retained records.
It cannot recreate the deleted temporary process state or infer successful
execution from an object digest. The process boundary includes the
recorded runners and their return-code checks. This comparison does not
execute Lean or raise the assurance stage.

## Producing the record

After the resumption and independent rechecks have finished, keep
`fresh-recognizer`, `resumed-parents`, `resumed-acceptance`, the logs,
`rechecked.json` and `resume.py` under one work directory. Use a new
output directory.

```sh
python3.12 -OBS "$reader" --bundle "$bundle" --dispatch "$dispatch" \
  --work "$work" --out "$out"
```

This also reads every source and compiled object, verifies the Lean
4.30.0 object headers, and compares the first objects against both
copies and the recheck records. It checks that the last seven modules
used the resumed parents. The output contains the records and a digest
inventory. Keep the entire output directory unchanged. The recorded
SHA-256 of `report.json` is pinned in the reader as `PIN`.
