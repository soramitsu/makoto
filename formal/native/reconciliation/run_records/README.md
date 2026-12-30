# Records of a native retail run

The [observer](../regenerated_run.h) writes one packet for each
instruction, one branch byte, the control samples and the initial register
bank. This package compares those files with the pinned reference stream
and with states computed by [regenerated_branches](../regenerated_branches/README.md).
It reads recordings as data after the emulator has stopped.

```sh
sh formal/native/reconciliation/run_records/test.sh
sh formal/native/reconciliation/regenerated_run.sh --controls
```

The second command sends the 57 changed inputs of `regenerated_branches`
through the readers and checks every refusal. Both commands need Kamotsu,
or the self-hosted driver in `MAKOTO_DRIVER`. The second also needs jq, and
a Kamotsu build of `regenerated_branches`.

| Mode | Purpose |
| --- | --- |
| `spans PROFILE COUNTS STREAM` | Split a packet stream into segments and print their sizes |
| `packets PROFILE COUNTS ARCHIVE ROOT INDICES continuous` | Compare one uninterrupted stream with the reference |
| `packets PROFILE COUNTS ARCHIVE ROOT INDICES segments` | Compare the stream of each listed segment |
| `controls SAMPLES` | Write the 712 expected control bytes |
| `observed regenerated ROOT STATES REQUEST INDICES` | Check `branches.bin`, `control.bin` and `bank.bin`. Use `snapshot` for the older model |
| `cuts MODULE PLAN ROWS` | Compare the partition in `BranchSegments.lean` with the schedule |

[profile.json](profile.json) pins the length, digest, instruction count and
number of segments of the complete reference. The reader keeps 32 KiB of a
stream in memory and always checks the digest of the entire reference, even
for a subset. The reference has 1.3 GB and is not part of the checkout, so
the tests use short streams.
