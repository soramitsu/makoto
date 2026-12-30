# Reconciliation release replay

Run `sh formal/native/reconciliation/batch_release/test.sh` with a Kamotsu
built from this checkout. The test uses disposable inputs and needs jq.
See [the goal transition recipes](../goal_transitions/README.md#replaying-the-archive)
for complete runs with the matching compiler and archived packages.

[The launcher](../carry_run.sh) checks the inventory, evidence digests,
proof counts and source projection before replay. It regenerates expected
sources and obtains the compiler arguments from the independent benchmark.
The archive may select a validated thread-clock setting. Its compiler
command lines must match the trusted recipe and are never executed.

[The build steps](../release_host.sh) verify the Ofuda with the local tools,
regenerate the C library and build a fresh release from the locked sources
with Lean outside the tool path. Makoto compares the lock, every rebuilt
file including witnesses, the generated C and the C object. The command
`image relink ARCHIVED REBUILT SELECTORS` checks the two Mach-O layouts,
section bytes, linked batch and unique direct wrapper call. It records
both whole-file digests because symbol paths, UUIDs and signatures can
change. Neither image is run.

`timing_replay --shortest` uses the same checked trials and transcript as
the detailed timing reader. It prints each metric as a round-tripping
decimal for the combined JSON report. Pass the option after the three
input paths.

`--controls` and `--controls --pay` exercise the source and receipt checks
on a private copy. Each isolated edit must yield its expected diagnostic,
then the pristine projection must be reproduced. These modes skip the
run manifest and compiler replay.
