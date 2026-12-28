# Pinned conformance driver repairs

The development pins in [sources.toml](../../sources.toml) include the fixes
for all 33 programs that had open obligations or load errors. The 17 library
commits change 32 `src/main.mkt` files and two conformance manifests. No
implementation changes are required. The six affected development patches
still have their original contents. The separate release and service export
revisions stay in [export-sources.toml](../../export-sources.toml).

## Result on Apple ARM64

The compiler built from the sources in `86ddf79e` replayed **467,209 of 467,209**
obligations with no open goals or unadmitted definitions. Counts repeat shared
dependencies once per driver. See [all 33 runs](replay.csv) and the
[recorded inputs and expected results](inventory.json).

| Starting point | Programs | Prior goals | Prior open | Replayed after repair |
| --- | ---: | ---: | ---: | ---: |
| Loaded | 31 | 425,318 | 105 | 425,433 |
| File driver refused with U0006 | 1 | — | — | 1,195 |
| Block stream refused with E0701 | 1 | — | — | 40,581 |

All 424,377 non-driver obligations from the 31 prior reports retained their
IDs, goal digests, replay verdicts, evidence profiles and open reasons. The
drivers themselves changed. Of the [105 formerly open IDs](original-open.csv),
45 now have different goal digests and 60 no longer occur.
For example, an input read that used to assert false on EOF now reports a
truncated record. Replaying the new program proves the obligations generated
for that program. The two previously refused packages had no earlier goal list.

The changes guard reads, narrow conversions and array indices, check returned
spans and make termination measures account for EOF. The IVM readers distinguish
a clean record boundary from an incomplete word. The file driver uses the 0.2
environment, filesystem and allocation effects. The block stream driver declares
its thread capability. The Kaigi and Pasta programs retain `makoto-linear/3`.
The other 31 use `makoto-linear/4`.

## Repeat the full survey

The [167-package survey](survey.csv) includes both Norito examples. The
other 134 packages outside the affected drivers replayed 1,228,507 obligations
with exactly the same IDs, goal digests, verdicts, evidence profiles and open
reasons as the original survey. Together the 167 reports contain 1,695,716
replayed obligations and zero open goals. The figures below for individual
checks are included in these totals.

Start in a clean Makoto checkout with the independent commits available
locally. In a fresh checkout, `python3.12 -B libraries/checkout.py` fetches
them. The survey command exports the committed Makoto tree, archives each
independent pin, checks each source hash and applies the selected development
patches to the new copy. Set `KAMOTSU` to a frozen native compiler.
In this shared checkout, keep the compiler queue wrapper. Omit `--slot` in
an isolated environment without that queue.

```sh
suite=libraries/conformance/driver-proofs
slot=target/services-build/slot/run.sh
work=$(mktemp -d)
python3.12 -B "$suite/survey.py" "$work/makoto" --prepare-from "$PWD" \
    --kamotsu "$KAMOTSU" --slot "$slot"
```

Omit `--prepare-from` to reuse a prepared tree. A repeatable `--package`
selects one or more full paths from the CSV, such as `libraries/ml_dsa/conformance`.
Each result must match its recorded source tree, profile, total and goal
inventory. The matched prior rows column covers all goals in the 134
unchanged programs and only the linked goals in the 31 repaired programs
that had prior reports. There is no comparison for a former load error.

## Replay just the 33 repaired drivers

Use Python 3.11 or newer, Git, and an immutable Kamotsu executable with native
proof support. From the Makoto root set `KAMOTSU` to that executable and
`PINNED_LIBRARIES` to the directory containing the 70 input libraries.
Use either of the following inputs, or a mix.

- For independent Git checkouts, the runner reads the exact commit in the
  inventory with `git archive`, ignoring working files. The commits correspond
  to the current development pins. For these checkouts it applies
  development patches from `$PINNED_LIBRARIES/patches` or the directory given
  by `--ports`. All required commits must be present locally. A Git archive
  must already contain its driver fixes.
- For exported directories, supply clean trees with development patches already
  applied. Include the plain directories `http1`, `serde_json` and `tokio`
  from the same Makoto revision. Extra files such as local build output will
  change the expected digest. Release exports use a different set of pins.
  The historical driver patches are used only for clean pre-fix exports
  matching the recorded `before` digest. Current exports skip this step.

```sh
suite=libraries/conformance/driver-proofs
slot=target/services-build/slot/run.sh
work=$(mktemp -d)
python3.12 -B "$suite/test_verify.py"
python3.12 -B "$suite/verify.py" "$PINNED_LIBRARIES" "$work/libraries" \
    --ports libraries/patches --kamotsu "$KAMOTSU" --slot "$slot"
```

In an isolated environment without the shared compiler queue, omit `--slot`
and the wrapper before direct compiler commands. Keep the wrapper in the
shared checkout. The output directory must be new and outside the inputs.
Omit `--kamotsu` for an assembly-only check. Add one or more
`--package` arguments, for example `--package ivm/conformance/memory`, to
select a subset. All 70 inputs are checked even for a subset.

The runner compares file paths, executable modes and bytes before and after
patching. It runs `proof-coverage` serially with evidence caching disabled.
It checks admission, counters, package profile, source identity and a SHA-256
digest of rows sorted by obligation ID. Each row contains the ID, goal digest,
verdict, evidence profile and open reason. The dependency comparison omits
only the `main::` rows. A different compiler binary is reported, and the
executable must stay unchanged throughout replay.

## Runtime checks

Use a disposable prepared copy. Building updates its locks and output files.

```sh
python3.12 -B "$suite/test_readers.py" "$work/libraries" --kamotsu "$KAMOTSU" --slot "$slot"
export KAMOTSU_JOBS=2 KAMOTSU_EVIDENCE_CACHE=off
python3.12 -B "$suite/test_records.py" --list | while IFS= read -r driver
do
    "$slot" "$KAMOTSU" --package "$work/libraries/$driver" build || exit 1
done
python3.12 -B "$suite/test_records.py" "$work/libraries"
```

The five IVM readers matched 16,392 complete records and refused 79 incomplete
prefixes without partial output. Ten checked drivers passed 236 process
tests, including 208 expected failures. These tests exercise known
answers, invalid records and boundary lengths. They cover selected cases on
the trusted stage S0 backend. Full Rust oracle comparisons, release verification
and verified code generation are outside this result.
