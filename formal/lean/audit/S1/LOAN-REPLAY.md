# Resumed recognizer replay

The [Makoto reader](loan_cases/src/resumed.mkt) checks a single
interrupted run of the [Core recognizer](loan_recognize.py). The host
supplies regenerated sources, a second independent import scan, historical
producer hashes and the retained records. Build Kamotsu from this
checkout. Set `KAMOTSU` to its absolute path or `S1_LOAN_DRIVER` to an
already built `s1_loan_cases` executable. For an archived comparison,
set `bundle` to the Sail qualification's `s1` directory and `dispatch`
to the dispatch qualification's `s1` directory.

```sh
reader=formal/lean/audit/S1/loan_recognize.py
python3.12 -OBS "$reader" --replay --bundle "$bundle" --dispatch "$dispatch" \
  --archive "$out"
```

Both modes measure the three **historical producer files** named in
[the replay plan](loan_cases/resumed.json). By default the host reads
their exact bytes with `git show` at the recorded revision and checks
each SHA-256. It never imports or executes that historical code. For a
shallow checkout or an exported tree, prepare a directory in a repository
that contains the revision and pass it to either command as
`--drivers "$drivers"`. Alternatively set `S1_HISTORICAL_SOURCE` to
the root of an export of that revision containing the three files at
`formal/lean/audit/S1/`. An explicit `--drivers` takes precedence.

```sh
revision=75826d8bebaf4d58fb26e4975809433e58be82864cdcf63fac33b1cf3953cb5f
drivers=$(mktemp -d)
for file in loan_machine.py loan_recognize.py corevc_mixed.py; do
  git --no-replace-objects show "$revision:formal/lean/audit/S1/$file" > "$drivers/$file"
done
```

The command regenerates 586 Lean sources and 1,048 direct project import edges,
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
python3.12 -OBS "$reader" --replay --bundle "$bundle" --dispatch "$dispatch" \
  --work "$work" --out "$out"
```

This also reads every source and compiled object, verifies the Lean
4.30.0 object headers, and compares the first objects against both
copies and the recheck records. It checks that the last seven modules
used the resumed parents. The output contains the records and a digest
inventory. Keep the entire output directory unchanged. The recorded
SHA-256 of `report.json` is pinned in the replay plan.

## Focused checks

`sh formal/lean/audit/S1/loan_cases/check.sh` includes a synthetic
586-module closure with 1,048 imports. It changes an import to form a
cycle, moves another across the stage boundary, and tests missing
objects, malformed hashes, duplicate launches and failed rechecks. The
fixture exercises the reader without authenticating the external packet.
