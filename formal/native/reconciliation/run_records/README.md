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
| `reference CHECKED AGAIN` | Compare the published report with a repeated check and print it without its register analysis |
| `visible KIND INDEX REFERENCE RECORD FIELDS` | Check the visible state of one segment and print its row of the report |
| `report MODEL MODE PROFILE VERSIONS CHECKED ROWS PACKETS OBSERVATIONS` | Join the results of one run in its report |
| `splice PROFILE REPORT MODULE PLAN CUTS SPLICED STATES` | Add the branch stream that joins the 33 separate processes |
| `words LIST` | Write a list of numbers as 64-bit words |

[profile.json](profile.json) pins the length, digest, instruction count and
number of segments of the complete reference. The reader keeps 32 KiB of a
stream in memory and always checks the digest of the entire reference, even
for a subset. The reference has 1.3 GB and is not part of the checkout, so
the tests use short streams.

The expected rows and refusals come from the Python functions that these
modes replaced, run on the same short files. The digests, stream sizes and
segment counts of the complete recording were replaced on both sides.
For `reference`, `visible`, `report` and `splice`, short data also stood in
for the results of the segment replay, the response reader, the packet and
sample comparisons and the branch prediction. These rows say nothing about
those checks.
