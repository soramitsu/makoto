# Joint execution trials

Run `sh formal/native/reconciliation/joint_trials/test.sh` with a local
Kamotsu. The portable controls check an independent set of original
observer and packet digests, all 79 policy slots, the 78,156-record
A32 layout and both report inventories. The test constructs its own
bytes. It does not require a linked Arm model.

For the [linked replay](../integrated.md), the two trial modes of
`integrated_build.sh` drive the existing count, vector, predicate,
search, A32 and conversion readers. Each reader independently derives
the input and answer streams for its execution family. The host checks
earlier observations, links a fresh C driver when requested and passes
the generated data to Makoto.

* `policy` encodes the actual enum order and selected replies, then emits
  a C observer and one expected byte per key.
* `exception` checks the clamped response layout and replaces exactly
  28 blocked bytes with the three expected undefined responses apiece.
  The C observer checks original state, exception tag, payload, source
  position and branch status. Its second and third responses are direct
  helper calls.
* The common family modes compare drivers and compose the disabled and
  enabled responses. `run` requires byte equality and empty diagnostics.
  `replay` uses the binary identity in the pinned report and makes no
  claim of a new execution.
* `seal` and `seal-policy` check the required suite names and emit the
  sorted report. The host checks its digest against the published pin
  before accepting the archive or publishing a fresh result.
