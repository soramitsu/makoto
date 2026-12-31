# Private instruction recording

Use a Kamotsu built from this checkout and run

```sh
d=formal/native/reconciliation
sh "$d/step_archive/test.sh"
sh "$d/step_replay.sh" --controls
```

The [execution driver](../step_replay.sh) gives `freeze` an absolute
source path and a fresh destination under a private temporary directory.
The reader inventories six files and 33 numbered directories. Each
directory must contain exactly `out`, `pc.bin` and `memory.bin`. It keeps
directory handles open and checks their named identities during traversal.
It rejects empty and oversized inputs, symbolic links and special files.

[The streaming copy](../../../../std/file_copy.spec.mkt) compares the
source descriptor with its earlier snapshot and checks the open file
and its name after copying. It uses a 32 KiB buffer even for the 2 GiB
instruction limit. Only a completed copy contributes a length and SHA-256
to the manifest. The caller discards the whole temporary directory on
any error. These checks detect file changes during individual reads.
They cannot establish a common capture time or the provenance of the
recording. Independent replay checks the recorded execution.

The test changes the original after copying, replaces a file between
inspection and opening, and checks the original ten ordered refusals.
It compares hashes and bytes at five sizes around block boundaries.
