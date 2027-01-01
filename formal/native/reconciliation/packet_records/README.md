# Release and assurance records

This reader replaces the checks that `semantics_packet.py` and
`assurance_packet.py` made on recorded files. The packet drivers
[semantics_packet.sh](../semantics_packet.sh) and
[assurance_packet.sh](../assurance_packet.sh) unpack the archives, run the
checks of this checkout and call the reader. It compares source lists,
test logs, coverage reports and search reports with pinned values.

| Mode | Input |
| --- | --- |
| `inputs PINS ROOT` | the three folders of the release review and the loop control |
| `release PINS ROOT REPO` | the interpreter change, its tests and both signed Norito releases |
| `folder DIR SHA256 LIMIT [NAME...]` | `report.json` and the files that it lists |
| `file DIR NAME LIMIT SHA256` | one file, copied to standard output |
| `current PINS ROOT BEFORE REPO` | the sources that changed since the parent packet |
| `restored BEFORE TREE` | the restored tree of the parent packet |
| `reports PINS ROOT` | the pinned reports of the assurance packet |
| `assurance PINS ROOT BEFORE REPO COMMANDS` | tests, coverage, releases, audits and searches |
| `real PINS ROOT S1` | the recounted goals of nine real packages |

`inputs`, `folder` and `reports` have nothing to report and answer `ok`. The
drivers refuse a request without an answer.

[pins.json](pins.json) holds the digests that were constants of the Python
drivers. The assurance values stay in [assurance_pins.json](../assurance_pins.json).
[commands.json](commands.json) maps a check that has been renamed since a
packet was recorded to the name in its log.

Run the portable tests from the repository root with jq, zip and Kamotsu
on PATH.

```sh
sh formal/native/reconciliation/packet_records/test.sh
sh formal/native/reconciliation/packet_records/drivers_test.sh
```

Both use made-up packets with the shapes and sizes that the reader
requires. The first test compares seven records with the output of the
Python drivers and applies the changes in [refusals.json](refusals.json).
Each must be refused with the recorded text. The second one runs both
drivers in a [modeled checkout](model.sh) whose checks are stubs. It
compares the arguments and the order of all calls with those of the Python
drivers. It also makes each request silent in turn, which the drivers must
refuse. The fixtures do not qualify a release. A replay of the issued
packets needs their archives.

The reader is stricter than the Python drivers. It refuses duplicate JSON
keys, digests that are not strings, unnormalized source paths and folders
inside a listed folder.
