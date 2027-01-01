# Offline reconciliation packets

The [Makoto checker](src/main.mkt) selects exact parent ZIP digests,
checks source continuity and the saved task list, and expands the local
recipes into command arguments. Each stage is an array of parallel
groups. Each group runs its commands in order. The `after` field in
[the manifest](manifest.json) gives the number of groups that must finish
before the remaining groups start. Inner completion needs the first two
groups. Effect coverage needs all three preceding groups.

The [host](../semantics_packet.py) authenticates files and reads ZIPs,
runs the selected local checks, and compares the generated inventories
with the recorded bytes. It builds this package in a temporary directory.
The packet supplies data. Its contents cannot select a program or change
the parent pins. The initial effect projection uses the existing
[independent inventory](../effect_index/src/main.mkt). The [later tables](src/coverage.mkt)
check the float conversion, pair the individual executions with both
independent logs, and compare register and memory observations.

## Choosing a reader

For a historical qualification, restore its exact revision and changes
as documented in the packet README. Use that revision's reader in the
restored tree. A packet that records an older audit source will fail
the source check in this checkout. Leave the recorded hashes intact.
The Rust paths in [the host](../semantics_packet.py) and
[the checker](src/main.mkt), and the Rust tests in
[the assurance pins](../assurance_pins.json), name parts of such packets.
They are data. The checks take the recorded interpreter source and the
recorded obligation generator from the Git history by their digests, and
refuse a packet whose digest no revision has. The complete source lists
of a packet still need its restored tree.

For a packet matching the current checkout, put a matched `kamotsu` and
`makotoc` on PATH. From the repository root, run the corresponding stage.

```sh
r=formal/native/reconciliation
python3.12 -OBS "$r/semantics_packet.py" --stage concrete "$PACKET" --jobs 3
```

The stages `retry`, `operands`, `inner` and `effects` support one or two
workers. `integrated`, `concrete`, `closure` and `semantics` support one to
four. Only `integrated` accepts `--records DIR`. Omitting `--stage` selects
`semantics`, which includes the concrete and closure replays.

Run `sh formal/native/reconciliation/packets/test.sh` with jq and shasum
for the fixture checks. The test compares the eight argument lists at
both worker limits with the original schedules adjusted for the current
S1, vector, terminal and retail launchers. Both retail checks use
[the runner](../integrated_runner.sh), first with `--observations`
and then in its default independent replay mode. The retry group selects barriers,
flags, register accessors, the feature bank and feature trials with
explicit modes of [the terminal driver](../terminal_boot.py).
The concrete group runs the [supplement](../concrete_supplement.sh)
with the recorded replay and its own archive. The test compares all three generated CSVs, including a quoted
multiline field. It also exercises source changes, malformed
plans and 21 inventory changes. The fixtures do not qualify a historical
release or run the archived programs.
