# Windows contract receipts

Run `sh formal/native/s1_contracts/test.sh` from the repository root
with a Kamotsu built from this checkout, zip, jq and shasum.

The [S1 launcher](../../lean/audit/S1/host_call_audit.sh) runs the
`contracts` job. It binds each program to the reviewed release through
the independent Ukehi and Lean observations. The [Makoto checker](src/main.mkt)
has four operations.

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
