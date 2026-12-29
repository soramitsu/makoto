# Closed frame fixtures

```sh
formal/native/frame_closed.sh "$image" "$core" --output "$out"
formal/native/frame_closed/test.sh
```

The command checks the linked Darwin image against the ordered Core table.
It executes five closed Unit functions on the original layout or seven on
the streaming layout. It requires no parameters, assumptions or effects.
Callee summaries use the separately established public frame contracts.
The interpreter checks private stack bounds, descriptors, disjoint mutable
loans and initialized bytes. It treats the process canary and unused tag
bits as symbolic inputs. CRC-64/XZ is evaluated by the scalar standard
library independently of the linked helper.

Each fixture must restore the caller ABI and return Unit. On the streaming
image all seven original proofs replay and all 20 instruction changes fail.
The host runs Lean and leanchecker on the regenerated module before printing
the report. The package test uses a small synthetic input to check both
fixture lists and rejects changed source shapes, linkage and instructions.
It can also take the absolute path to a prebuilt `frame_closed` executable.

Release proofs use two more modes of the same executable. `observe` returns
the full branch conditions, ordered call sites, private objects, CRC spans
and typed expressions for each fixture. `guard` checks the frame's saved
canary against both direct stores and complete writable callee loans.
Its negative control redirects the actual Header return register and must
reach the corresponding inspector with an overlapping slot.
