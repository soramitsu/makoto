# AdvSIMD conversion trials

Run `sh formal/native/reconciliation/simd_trials/test.sh` with a Kamotsu
built from the same checkout, or pass the path to a frozen executable.
The test uses [the 108 conversion selectors](converters.json) and golden
hashes from the independent arithmetic and instruction readers. It
requires neither a Sail installation nor a CPU with those extensions.

The [vector driver](../vector_replay/README.md) uses the full authenticated
dispatch table. The [closure driver](../fixed_closure/README.md) checks the
80 conversions to integers with all 64 control combinations and
first-fault cases. The [scalar trials](../float_trials/README.md) use
the same [conversion arithmetic](../../../../std/binary_conversion.mkt)
and check every binary16 answer separately with an
[independent fixed-point calculation](../float_trials/src/half_check.mkt).
The host compares every simulated machine state against each linked
observer in the full live runs.

The executable accepts these inputs.

| Command | Result |
| --- | --- |
| `forms selectors.json` | The legal forms in issue order followed by the rejected selector words |
| `seeds`, `answers forms.json` | Four 15-word register frames or the expected result of each form on each frame |
| `groups requests.bin` | A frame and requests grouped into programs of at most 64 resets each |
| `traps rows.bin` | One invalid trap per rejected word and one disabled trap per active tag |
| `merge forms.json` | All four rounding directions with destination merging |
| `sweep forms.json START LANES` | Up to 32 programs visiting binary16 values in order with 1, 4 or 8 lanes |
| `controls fixed.json START` | Four control combinations, each with three input vectors |
| `exceptions fixed.json START` | Enabled traps in each lane of eight consecutive forms |

Program pages begin with a little-endian 32-bit continuation cursor.
Start at zero and stop when the returned cursor is zero. Every packet
has a one-byte trial kind, a one-byte trapping lane (255 for none),
a 32-bit instruction count, the 32-bit words and one 111-word state
before execution and after each instruction. State words are 64 bits.
The cursor bounds memory during the exhaustive sweep of 65,536 values.

## Producer identity

The archived reports identify the original producers in their `oracle`
and `oracles` fields. The [manifest](oracles.json) distinguishes those
historical digests from the current source hashes. The `oracles` command
checks the current files before returning the recorded identities.
Changing the readers requires updating those source hashes after
checking the new programs and results. The archived fields retain
their original meaning. The complete replay still compares every
table, program and observation digest against the pinned report.
