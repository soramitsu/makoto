# Timed closure and adaptive caller

From the repository root, use a Kamotsu built from this checkout. The first
command checks the five measured builds. The second adds the valid-first
candidate, replays the Lean proof and exercises the mutation controls.

```sh
study=/path/to/niuepay-range-checks
candidate=/path/to/niuepay-valid-first/first/chain
sh formal/native/reconciliation/adaptive_caller.sh "$study"
sh formal/native/reconciliation/adaptive_caller.sh "$study" \
  --candidate "$candidate" --mutations --lean-bin /path/to/lean-4.30.0/bin
```

The candidate may also be a path to its `measure` file. The driver builds
the [image reader](../../image), [batch adapter](../batch_adapter) and
this package in a temporary directory. To reuse qualified builds, set
`MACHO_IMAGE`, `BATCH_ADAPTER` and `TIMED_CLOSURE` to the corresponding
executables. The measured binaries are inputs only.

[Image extraction](src/caller_links.mkt) reads one snapshot per image,
checks its SHA-256 and the linked batch digest and frame against the
[pinned study](caller-links.json), and resolves the assertion handler.
The [family check](src/caller_family.mkt) compares the closure and adapter
to the guarded build, accounting for their relocated calls. It independently
decodes the sixteen ranges and checks the observed call addresses.

Each selected mutation run checks 8,992 closure bit flips. The decoder
rejects 8,950. The other 42 change a MOVZ destination width but preserve
the schedule. The exact byte comparison rejects all 11,456 single-bit
changes across the closure and adapter. The adapter's own reader checks
its 2,464 flips and a changed target. With `--lean-bin`, [source generation](src/caller_lean.mkt)
uses the local proof templates. Lean and `leanchecker` run in a fresh
directory. The report reader checks 22 named axiom reports or 24 with
the candidate.

## Archive-free regression

```sh
sh formal/native/reconciliation/timed_closure/test.sh
ADAPTIVE_LEAN_BIN=/path/to/lean-4.30.0/bin \
  sh formal/native/reconciliation/timed_closure/test.sh /path/to/timed_closure
```

The regression requires `jq`, `xxd` and `gzip`. The compressed fixture
contains six modeled caller packets and the adapter observations. It
checks the five- and six-image JSON reports with and without controls,
the exact bytes of three generated Lean sources, and changed addresses,
instructions, pins and theorem reports. The expected digests come from
the independent reader. Set `ADAPTIVE_LEAN_BIN` to replay both proof
modules locally. Only the study commands above check the original linked
executables against their pins.
