# Retail step replay controls

Use Kamotsu built from this checkout. The portable test uses synthetic
wire records and saved results. From the repository root, run

```sh
d=formal/native/reconciliation
sh "$d/step_controls/test.sh"
```

For a synthetic schedule of 20,069,979 PC records, set
`MAKOTO_TEST_STEP_HISTORY=1` when running the portable test. It checks the
entire 80,444,388-byte result and the Lean runner's publication format.
The ordinary test checks the pinned C observer and a small runtime fixture,
including missing and doubled hooks, along with malformed replay results.

In the [vector audit environment](../grouped-arm64.md), run the live
file controls with

```sh
"$py" -OB "$d/step_replay.py" --controls
```

The [segment driver](../vector_segmented.py) supplies the authenticated
Sail runtime to `segmented`, which verifies the original hash and adds two
byte tracing hooks. The `instrument` mode verifies the three original
observer files before emitting the updated header and runtime. Each
replacement requires a unique site, except for exactly three vector reads.
These files are for trusted local builds. The launcher never runs a
saved observer from an archive.

The [observer](../step_replay.py) copies the archive through bounded
file descriptors, exercises replacement during open, and collects
framing, instrumentation and mode-selection errors. The [Makoto
checker](src/main.mkt) checks the private snapshot identity and 22
ordered refusals. With `MAKOTO_TEST_STEP_RUN` pointing at a local
recording, it also checks the 96 reconstructed entry records, six
refusals, 17 caller pieces, the first and last step indices and the
107,714 total caller bytes.

The `history` mode checks each of the 33 state counts against its PC
stream and reconstructs the complete schedule. The `publication` mode
checks the independent executable's six totals, exact stream extent and
96 result bytes, then binds its report to the schedule digest. This
does not establish that a synthetic or unexecuted schedule describes a
real instruction stream.

In the production replay and the optional runner test, Makoto scans
the first 65,536 stream bytes and emits twenty damaged prefixes. Each
ends in a selected record. For each runner response it regenerates
the expected failing step and reason, and requires a positive exit
status and no published result. Only the final check with all twenty
responses returns the report. The Lean executor remains independent.

Only set `MAKOTO_TEST_STEP_RUNNER` to the trusted, locally built
runner in the reproduction instructions. The optional test uses it
with the recording and the linked program under `target/services-02`.
The production replay builds its own runner from the verified sources.
