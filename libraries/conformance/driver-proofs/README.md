# Pinned conformance driver repairs

These test-only patches cover the 33 programs with open obligations or load errors
in the 167-package pinned library comparison. They apply to 32 `src/main.mkt`
files and two conformance manifests across 17 libraries. The patches leave the
library implementations, production compiler, proof profiles of loaded programs
and default package selections unchanged.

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

## Replay

Use Python 3.11 or newer, Git, and an immutable Kamotsu executable with native
proof support. From the Makoto root set `KAMOTSU` to that executable and
`PINNED_LIBRARIES` to the directory containing the 70 input libraries.
Use either of the following inputs, or a mix.

- For independent Git checkouts, the runner reads the exact commit in the
  inventory with `git archive`, ignoring working files. The commits correspond
  to `libraries/sources.toml` at `86ddf79e`. For these checkouts it applies
  development patches from `$PINNED_LIBRARIES/patches` or the directory given
  by `--ports`. All required commits must be present locally.
- For exported directories, supply clean trees with development patches already
  applied. Include the plain directories `http1`, `serde_json` and `tokio`
  from the same Makoto revision. Extra files such as local build output will
  change the expected digest. Release exports use a different set of pins.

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
