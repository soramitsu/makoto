# Grouped ARM64 qualification

Run from the repository root with a Kamotsu built from this checkout.
Use the environment and measured archives described in the
[grouped study](../grouped-arm64.md#reproduction).

```sh
d=formal/native/reconciliation
sh "$d/grouped_project/test.sh"
export UNICORN_SDK="$sdk" SLEIGH_ENGINE="$work/engine"
PYTHON="$py" sh "$d/vector_verify.sh" --evidence "$e" --output "$work/linked" \
    --sail "$sail" --proofs "$proofs" --lean-bin "$LEAN_BIN"
```

Set `sdk` to the installed Unicorn folder. The [engine script](../pcode_effects/engine.sh)
creates `$work/engine`. The output directory must be new. The source check can also be run
alone with `--evidence "$e" --source-only`. Use `--sources-only` instead
to emit the ordered Lean inputs for the segmented proof family.

The [Makoto driver](src/main.mkt) checks the generated C and eight
archived inputs, binds the original Core identity before canonicalization,
and constructs the 15 modules in [import order](prints.json). All four
projections of the five batch sites and sixteen scalar EXT instructions
must agree. Only the checkout provides proof code and the list of
declarations. The shell runs Lean and leanchecker in a fresh directory,
then the [projection checker](../projection/src/main.mkt) reads their
logs. Every reported dependency belongs to the checked source.

The [observer](../grouped_observe.sh) replays the release, generates the
C and runs the live solver, decoder and emulator checks. Two Python
programs remain, `vector_scalar.py` for the scalar fallback and
`adaptive_proof.py` for the rows of the collected loop. The native driver
selects the observations, binds the caller and suffix to both images, and
constructs the archives.
The [report checker](../grouped_reports/README.md) validates the two
layouts, including the additional retail and caller results for the chain.

## Reproduction limits

The offline fixture uses checked expressions from the Delta test Core,
the instruction fields from `BlockedVSet.lean` and `BlockedHelpers.lean`,
and a recorded Lean 4.30.0 replay. It checks all source bytes in order,
the 161 theorem reports, both request inventories and the rebuilt link
bindings. It also checks changed inputs, omitted modules, disagreement
between links and the production refusal of a synthetic image.

During migration, fresh Lean runs matched the previous generator on
all 45 source, object and log files. A separate comparison on disposable
copies used modeled C, Core and image identities and synthetic observations
for both layouts. All four JSON reports and console output matched byte
for byte. The two drivers agreed on 25 rejection cases. The production
identities are unchanged. The original measured images, source archive,
Sail model and solver evidence are still needed for live qualification.
