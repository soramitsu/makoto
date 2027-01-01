# Linked proof extensions

[Makoto](src/main.mkt) fills five Lean templates. Instructions must fit in 32 bits.
The capture table, generator constants and addresses can span 64 bits.
The report checker compares inherited file digests,
requires each additional Lean source to match its local generator,
rejects shadowing, and checks the dependency lines in declaration order.
The digest covers the original log, including wrapped lines. The
[module list](modules.json) records the namespace, dependency targets and
predecessor for each stage.

The [build host](../projection_verify.sh) supplies observations from the
independent image decoders and invokes Lean and leanchecker on local
sources. The default stage is projection. Boundary, refill, push, bridge
and lifetime additionally require a fresh `--image`. Each rebuild starts
in a new output directory and rechecks its predecessor before extending it.
The Makoto `route` command follows the local module plan back to the
stack proof. For each extension, `project` selects literal inputs from the
independent observations and reads the remaining Lean files locally.
After compilation, `inspect` reopens both proof trees, binds ordered
dependency lines to the original log bytes and checks the full inventory.

The [archive host](../lifetime_archive.sh) checks the inventory and
[fingerprint](archives.json) of every predecessor before reading its
proofs. It passes regenerated modules, independent machine observations
and the inherited totals to the [Makoto checker](src/archive.mkt).
The checker recounts theorem lists and checks each image’s coverage,
including the visit count of every destructor instruction. The archive
host compares the complete proof report to its original bytes.

Both hosts accept `--stage capture`, `seed`, `projection`, `boundary`,
`refill`, `push`, `bridge` or `lifetime`. The build host takes the
previous qualification as `--archive`. The archive host takes the
qualification being checked and defaults to lifetime.

The [control host](../lifetime_controls.sh) runs individual Lean
processes. Makoto [prepares each edit](src/controls.mkt), compares
the independent rebuild to the retained data and validates the resulting
diagnostics. The [capture controls](capture.json)
change the full local source and check each named theorem's dependency
list. For the other stages, Makoto edits a single theorem prefix and
checks the Lean exit code, filename, diagnostic and exact range required
by that stage. The [seed controls](seed.json) also require a failed axiom
report for the named theorem, including the private `SeedLoop.succSeed`.
The [acquire host](../acquire_verify.sh) checks the inherited lifetime
inventory and the regenerated report against separate pins before
the acquisition controls load a rebuilt dependency. It uses the
[reservation reader](../reservation_replay.sh) for the image checks.
See [the replay guide](../README.md) for complete commands.

Run from the root with a current Makoto toolchain, jq and shasum.

```sh
leanbin=$(cd formal/lean && dirname "$(elan which lean)")
sh formal/native/reconciliation/proof_series/test.sh "$leanbin"
```

The test checks the complete eight-stage route, all 110 projected modules,
the inherited inventory and changed source and log bytes.
It compares five image literals and 165 edited local sources
and line ranges against independent reference digests. A small false
claim checks both the Lean diagnostic and the named theorem’s failed
axiom report. The full historical controls
also require their matching trusted Lean imports and archived evidence.
