# Retail trajectory checks

Use Kamotsu built from this checkout. From the repository root, run

```sh
d=formal/native/reconciliation
sh "$d/trajectory_checks/test.sh"
sh "$d/trajectory.sh" --controls
```

The portable test supplies synthetic files for the 33 checkpoints and
saved observations for the control checks. The second command reads the
local handler modules and exercises the archive reader, report checks,
assembler and generator interfaces. Set `LEAN_BIN` to the Lean 4.30.0
binary directory to also check that the kernel rejects an invalid
specialization. Set `MAKOTO_TEST_TRAJECTORY` to the pinned source JSON
to check the module closure, 489 call pages and seven changes to the
declarations. The [reproduction instructions](../retail-trajectory.md)
include both options and the full Lean replay.

The [Makoto program](src/main.mkt) checks the lengths and streaming
SHA-256 of all 67,903,952 checkpoint bytes in order. Only after the
digest matches does it release 4,976 bytes of register data from each
file. It checks the hashes of the two sets of dependency reports and
requires the seven complete theorem names and axiom lists. It also
selects the control inputs and checks each observed verdict in order.

[Source assembly](src/generation.mkt) consumes the authenticated retail
base, the local Lean modules and three streams of proposed sources.
`std::lean_sources::proposals` checks the record boundaries, names and
UTF-8. Assembly rejects overlapping modules and requires every new module
in the import closure. The published file contains only the base trajectory.
The separately pinned direct handlers are optional replay inputs.

The [driver](../trajectory.sh) invokes the native readers, then launches
Lean and leanchecker in a private directory. It never stages a supplied
object file. The native report reader matches each completion to exactly
one source. Replaying the synthetic checkpoints and report fixtures alone
does not authenticate a retained archive.
