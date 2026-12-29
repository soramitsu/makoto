# Windows contract receipts

Run `sh formal/native/s1_contracts/test.sh` from the repository root
with a Kamotsu built from this checkout, zip, jq and shasum.

The [S1 launcher](../../lean/audit/S1/host_call_audit.sh) runs the
`contracts` job. It binds each program to the reviewed release through
the independent Ukehi and Lean observations. The [Makoto checker](src/main.mkt)
supports the following operations.

* `stage NAME CORE OFUDA ZIP DIR` writes to an empty directory supplied
  by the caller. Function slots follow Core order. Each slot retains its
  receipts in obligation order. Example proofs are checked but consume no
  function slots. Defined programs have no counts file. Service routes have
  an empty counts file.
* `verify` takes the same arguments after the probes finish. It recomputes
  the table and compares the exact staged bytes, including the directory
  inventory. The launcher separately rechecks the release and observations.
* `member ZIP NAME` writes one member to stdout after checking the ZIP
  directory, size and CRC. The [Gate audit](../../lean/audit/S1/gate.sh)
  uses this for `gate.ofuda`. The limits for this command are 256 MiB for
  the archive and 64 MiB for the member.
* `unpack SERVICE ZIP EMPTY_DIRECTORY` writes the Ofuda to stdout.
  It checks each referenced receipt against its tagged digest before
  writing any file. Only the lowercase digest keys become file names.
  The [Files audit](../../lean/audit/S1/files.sh) checks the statements
  and original receipt bytes independently after this step.
* `stage-ordered NAME CORE UKEHI ZIP DIR` exports every public question
  in observer order, including service and example receipts. It checks
  the Core digest, definition and prelude identities, Ukehi rules, class,
  obligation ID and goal digest against the Ofuda in the same ZIP.
  The destination must be empty. The files are `ofuda` and
  `0.cert`, `1.cert`, ... in question order.
* `verify-ordered` takes the same arguments and compares the entire
  export byte for byte. Both commands print the target and build.
* `suite FILE` consumes ordered JSON rows of the form
  `[name,[target,build],bodyCount]`. It requires all 15 programs from one
  target and build and emits the expected verdict for each and the body
  totals. Echo remains outside the complete contract proof.

For scalar inputs, [std::zip](../../../std/zip.spec.mkt) indexes the
original archive. The checker reads stored or raw DEFLATE members through
[flate2](../../../libraries/flate2), validates lengths and CRC-32, and
recomputes the tagged evidence digest on the original bytes. It also
checks the proof base, goal and ID. No archive path is extracted to disk.
The reader accepts the single-disk ZIP32 format of the reviewed bundles.
It limits Core and Ofuda to 64 MiB each, the archive to 512 MiB and the
sum of decoded receipts to 256 MiB.

The test constructs independent receipts and exercises both archive
encodings. The [Lean probe](../../lean/audit/S1/WindowsContractsProbe.lean)
checks the actual program. Receipt staging alone establishes no contract.

## Replay public arithmetic receipts

Use the matching Core and observer files produced by the Windows release
run of [real_goals.sh](../../lean/audit/S1/real_goals.sh). Keep the checked
task-levels tree and the reviewed and provider archives from that run.

```sh
sh formal/lean/audit/S1/windows_receipts.sh \
  --work /tmp/windows-receipt-audit --inputs "$questions/inputs" \
  --reviewed "$reviewed" --provider "$provider" --checked "$levels"
```

The [launcher](../../lean/audit/S1/windows_receipts.sh) takes a fresh work
directory. It checks all 15 archives use one target and build, replays the
ordered receipts, and checks each input and export again. Its expected
report lists every successful obligation by package, ordinal and ID.

The [source theorem](../../lean/audit/S1/HostMixedReceiptSource.lean)
identifies each accepted claim in canonical Core and Ukehi inputs.
Arithmetic replay tries direct and interval witnesses on the exact
certificate bytes. It can drop unsupported premises and use proved facts
about sequence lengths. Exhausted searches, other selectors and missing
interval evidence remain open on this path. Rules v1 additionally retain
internal call laws. The audit does not replace the matching release
verifier or establish the remaining scheduler obligations.
