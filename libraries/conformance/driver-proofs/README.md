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

The recorded results belong to the library pins of revision `405edbf65`. Set
`CHECKOUT` to a clean Makoto checkout of that revision with the independent
commits available locally. In a fresh checkout, `python3.12 -B
libraries/checkout.py` fetches them. The survey command exports the committed
Makoto tree, archives each independent pin, checks each source hash and applies
the selected development patches to the new copy. Set `KAMOTSU` to a frozen
native prover and `BIN` to the [self-hosted tools](../../../toolchain/README.md),
by default `target/toolchain`. If the machine has a queue for compilers, name
its wrapper with `--slot`.

```sh
suite=libraries/conformance/driver-proofs
work=$(mktemp -d)
sh "$suite/survey.sh" "$work/makoto" --prepare-from "$CHECKOUT" --kamotsu "$KAMOTSU"
```

Omit `--prepare-from` to reuse a prepared tree. A repeatable `--package`
selects one or more full paths from the CSV, such as `libraries/ml_dsa/conformance`.
Each result must match its recorded source tree, profile, total and goal
inventory. A row of the CSV without a package name is refused, which the Python
version accepted. The matched prior rows column covers all goals in the 134
unchanged programs and only the linked goals in the 31 repaired programs
that had prior reports. There is no comparison for a former load error.

## Replay just the 33 repaired drivers

Use Git, a C11 compiler, the self-hosted tools and an immutable Kamotsu
executable with native proof support. From the Makoto root set `KAMOTSU` to
that executable and `PINNED_LIBRARIES` to the directory containing the 70 input
libraries. The prover is a separate program that these scripts only call.
Use either of the following inputs, or a mix.

- For independent Git checkouts, the runner reads the exact commit in the
  inventory with `git archive`, ignoring working files. The commits are the
  development pins of revision `405edbf65`. For these checkouts it applies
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
work=$(mktemp -d)
sh "$suite/test.sh"
sh "$suite/verify.sh" "$PINNED_LIBRARIES" "$work/libraries" \
    --ports "$CHECKOUT/libraries/patches" --kamotsu "$KAMOTSU"
```

`--slot` works as in the survey. The output directory must be new and outside
the inputs. Omit `--kamotsu` for an assembly-only check. Add one or more
`--package` arguments, for example `--package ivm/conformance/memory`, to
select a subset. All 70 inputs are checked even for a subset.

The runner compares file paths, executable modes and bytes before and after
patching. It runs `proof-coverage` serially with evidence caching disabled.
It checks admission, counters, package profile, source identity and a SHA-256
digest of rows sorted by obligation ID. Each row contains the ID, goal digest,
verdict, evidence profile and open reason. The dependency comparison omits
only the `main::` rows. A different compiler binary is reported, and the
executable must stay unchanged throughout replay. The [Makoto program](tool)
reads the inventory, the survey and the prover's reports, and computes the
digests.

Take `libraries/patches` and the plain directories `http1`, `serde_json` and
`tokio` from revision `405edbf65` as well. `69d620fa0` moved the pins of
`curve25519_dalek` and `ed25519_dalek`, and `http1` has changed since. With the
present `sources.toml`, `test.sh` therefore reports one failed test,
`inventory_uses_catalogue_revisions`. All 22 tests pass with the one of
`405edbf65`.

## Runtime checks

Both scripts compile the drivers with `makoto-package build-checked` in their
own work directory and leave the prepared copy unchanged. `SANITIZE=1` adds the
C sanitizers. `records.sh` also takes the names of single drivers after the
directory. A process may use 180 seconds of processor time, or 1,800 with the
sanitizers.

```sh
sh "$suite/readers.sh" "$work/libraries"
sh "$suite/records.sh" "$work/libraries"
```

The five IVM readers matched 16,392 complete records and refused 79 incomplete
prefixes without partial output. The readers run one after another on each
record. If one of the first four returns a number at the end of the input, the
next reader still refuses the record, so this test doesn't notice the fault.
The Python version had the same limit. Ten checked drivers passed 236 process
tests, including 208 expected failures. Nine of them also passed their 231
tests with the sanitizers. `blst/conformance` reached the earlier limit of 180
seconds there and has not completed a run with the present one. These tests
exercise known answers, invalid records and boundary lengths. They cover
selected cases on the self-hosted C backend. Full Rust oracle comparisons,
release verification and verified code generation are outside this result.

The earlier Python versions of these tools are in revision `924fb0a69`. The old
reader test needs `kamotsu build`, so it was compared with `readers.sh` in
parts: its records, its expected answers, the source of its probe and its
checks of the running probe.
