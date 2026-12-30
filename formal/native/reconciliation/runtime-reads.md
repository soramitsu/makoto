# Register reads and unmatched exceptions in Sail 0.19

**The stock optimized translation is inequivalent to its input.** An
ordinary T16 MOVS reached from reset sets the right register, then advances
the PC by four instead of two. It skips a second MOVS. A supervisor call
saves the wrong return address and sets the wrong syndrome bit. See
[the boot programs](thumb-reset.md) for all three C profiles, including
the more extensive private repair, and [the control proof](top-control.md)
for unconditional and guarded results. An unmatched exception can also
fall through a handler and allow later effects. This second discrepancy
was reached in the small program below and in a scripted wrapper run.
[A reset experiment](dispatch-pending.md) now reaches the unmatched
exit on 23 A32 and T32 programs. It stops at the restored exception
flag before reading the unassigned unit. It does not infer a native
post-hook effect after that point.

## Isolating the causes

The stock constant folder in `src/lib/constant_fold.ml` substitutes
`V_attempted_read` on a register read. The generic comparison in
`src/lib/value.ml` can compare that value to an enum member and return
false. The comparison then appears constant. The optimized C loses a
read of `__ThisInstrEnc`. The other problem arises in
`src/lib/jib_compile.ml`, where the code restoring `Have_exception` after
a failed match lacks an exit from the enclosing exception region.

[The experiment](runtime_reads/README.md) compiles [one Sail source](RuntimeReads.sail)
with four recipes. It executes [the harness](runtime_reads.c) using the
emitted C and the official runtime at both Clang `-O0` and `-O2`.
All four encodings are used for each build, giving 32 trials. Each row
below gives the observed T16 output at both optimization levels. The
other encodings return 32 and complete normally, including the case
whose exception is caught.

| Sail compiler | `-Oconstant_fold` | Width | Exception pending | Statement following catch executed |
| --- | --- | ---: | ---: | ---: |
| Stock | On | 32 | 1 | 1 |
| Stock | Off | 16 | 1 | 1 |
| Private | On | 16 | 1 | 0 |
| Private | Off | 16 | 1 | 0 |

[The local compiler patch](sail-runtime-reads.patch) stops constant
evaluation on an attempted register read. When no catch arm matches,
it routes the pending exception through cleanup and the exit of that
region. It preserves the exception and location. This is a candidate
compiler fix. Qualifying other Sail programs, plugins, nested exceptional
cleanup paths and all allocation behavior requires more work. The
installed tools and the upstream Arm model are unchanged.

## Reproduction

Use the directory conventions in [dispatch.md](dispatch.md), with
absolute paths. Use the OCaml 5.2.1 switch used for
[regeneration](regenerated-sail.md), with its Sail 0.19 build dependencies
and Dune on the path. Set `op` to its prefix and `z3` to the same Z3
executable. Use the system Apple Clang for C compilation. Set `py` to
the Python 3.12 environment with the earlier Capstone and Z3 dependencies.
The source releases are in the Sail packet.

```sh
d="$PWD/formal/native/reconciliation"
release="$prior/inputs/releases/sail-0.19.tbz"
arm="$prior/inputs/new/arm-v9.4-a/src"
fixed="$work/fixed-source"
plugins="$work/plugins"
mkdir "$fixed" "$plugins"
tar -xjf "$release" -C "$fixed" --strip-components=1
(
  cd "$fixed"
  git apply --whitespace=error "$d/sail-runtime-reads.patch"
  dune build --release -j 2 src/bin/sail.exe \
    $(find src -name 'sail_plugin_*.ml' | sort | sed 's/\.ml$/.cmxs/')
  find _build/default/src -name 'sail_plugin_*.cmxs' -exec cp {} "$plugins" \;
)
stock="$op/bin/sail"
original="$op/share/libsail/plugins"
export KAMOTSU="$PWD/target/release/kamotsu"
sh "$d/runtime_reads.sh" --packet "$prior" --stock "$stock" \
  --plugins "$original" --fixed "$fixed" --fixed-plugins "$plugins" \
  --gmp "$gmp" --z3 "$z3" --out "$work/reads"
sh "$d/regenerate_sail.sh" --arm "$arm" --release "$release" \
  --sail "$stock" --plugins "$original" --z3 "$z3" \
  --no-constant-fold --out "$work/no-fold"
sh "$d/regenerate_sail.sh" --arm "$arm" --release "$release" \
  --sail "$fixed/_build/default/src/bin/sail.exe" --plugins "$plugins" \
  --z3 "$z3" --out "$work/fixed"
```

Both translations use all 22 Arm inputs, an empty solver cache and
the standard library from the original release. Only the stock control
drops `-Oconstant_fold`. The first control run used a private copy of
the driver with the same argument removed. The checked-in option now
implements that change. The [execution driver](compiler_execution.sh)
uses the [Makoto checker](compiler_inputs/README.md) to compare the actual
recipes and library inputs with the parent build.
It checks tool hashes against the small experiment. Rebuilt tools can
differ in their byte identities. The saved hashes identify the measured
toolchains. Keep each compiler and all plugins fixed across both runs.
The recipe controls, the local build with its reset cases and the
selections `dispatch` and `inventory` run with Makoto readers. The driver
starts [compiler_execution.py](compiler_execution.py) for the instruction
handlers of `--select retail`, for `--evidence`, for `--archive` and for
the corrected profile, with `python3.12` or the program in `PYTHON`.

Set `evidence` to the original local service evidence root containing
`niuepay-machine` for full continuous runs. One build object per recipe
is used for the boot programs and any continuous replay. The check
against [dispatch inputs](compiler_views/README.md) re-extracts both
selectors and actual parameters and repeats the native probes.

```sh
for mode in no-fold fixed; do
  sh "$d/compiler_execution.sh" --packet "$prior" --base "$field" \
    --build "$work/$mode" --tests "$work/reads" --profile "$mode" \
    --dispatch "$packet/arm64/dispatch" --gmp "$gmp" --out "$work/checked-$mode"
done
sh "$d/compiler_execution.sh" --packet "$prior" --build "$work/no-fold" \
  --tests "$work/reads" --profile no-fold --gmp "$gmp" --out "$work/variant-no-fold" \
  --evidence "$evidence"
sh "$d/compiler_execution.sh" --packet "$prior" --build "$work/fixed" \
  --tests "$work/reads" --profile fixed --gmp "$gmp" --out "$work/variant-fixed" \
  --evidence "$evidence"
sh "$d/compiler_execution.sh" --profile corrected --packet "$prior" --evidence "$evidence" \
  --gmp "$gmp" --out "$work/corrected"
```

## Full model results

The two new builds and the original optimized build use the same
ordered Arm and library inputs. The full generated C files in the new
packet reside under `arm64/compiler/{fixed,no-fold}/arm-v9.4-a/c`.

| Measurement | Repaired, optimized | Stock, no constant folding |
| --- | ---: | ---: |
| C source bytes | 162,077,784 | 174,667,230 |
| Indexed z-prefixed function bodies | 15,387 | 15,516 |
| Additional bodies compared to the optimized original | 14 | 143 |
| Original bodies no longer present | 0 | 0 |
| Identical bodies | 347 | 99 |
| Only local numbers changed | 14,919 | 9,101 |
| Other changed bodies | 107 | 6,173 |
| Of the 62 retail decoder bodies, other changes | 0 | 5 |
| Of the 35 retail execution bodies, other changes | 5 | 20 |
| Static scratch integers in these 97 bodies | 1,194 | 1,214 |
| Static scratch bit vectors in these 97 bodies | 489 | 509 |

The repaired C has SHA-256
`296a03192944291f21b8619ef83c49e3a71a9bd6b17910c5a5c58c46a4d08b76`.
The stock control has SHA-256
`8663cfdfca7511dd98a635fe9d22a352c9ecd1a119ab4d77892419a225f39f5f`.
The census compares complete token streams against the original
emission with a per-function bijection for generated temporary names
and labels. A matching body can still use a changed callee or global.

Both translations reproduced the 67 generated dispatch modules, the
164,361 native dispatch probes and the retail proof inputs for all
971 sites. This included 808 distinct requests, 1,455 execution paths,
288 alignment cases and 2,560 memory transfers. Rerunning the three
extraction passes reproduced both complete sets of reports. For each
new build all 14 reset traces matched the dynamic-width profile at
every one of 55 fields over 176 instructions. Both matched all 224
[condition observations](thumb-condition.md) as well. Dropping constant
folding alone still leaves the unmatched catch defect, as the small
experiment shows. The [repaired wrapper proof](top-variant.md) and
[terminal decoder proof](terminal.md) concern the private compiler.

### Extra helper calls in the control

With folding disabled the C code calls `zZeros` with a literal width
of 12, queries `zHaveFP16Ext` and initializes some temporaries with
`undefined_int`. [The control reader](reader_checks/README.md) requires this
specific C digest and the pinned Sail runtime. It checks the two C
helpers token by token, the zero initializer, `UNIT` and the conversion
to an unsigned value. The extra interpretation is enabled only for
the duration of this control. Its scratch inventory is checked against
the control counts. [Regression tests](reader_checks/README.md)
reject a nonliteral width with value 12, changed runtime constants,
changed helpers and invalid argument forms. The original reader path
continues to reject the extra primitives.

```sh
(
  export MAKOTO_PRIOR="$prior" MAKOTO_READS="$packet/arm64/compiler/reads"
  export MAKOTO_PENDING="$packet/arm64/compiler/pending"
  export MAKOTO_REFERENCE="$packet/arm64/thumb/collection"
  export MAKOTO_NOFOLD_C="$work/no-fold/arm-v9.4-a/c/armv9.c"
  export MAKOTO_TEST_CORRESPONDENCE="$field" LEAN_BIN="$leanbin"
  cd "$d"
  sh runtime_reads/test.sh
  sh compiler_inputs/test.sh
  sh compiler_views/test.sh
  sh compiler_execution.sh --controls --packet "$MAKOTO_PRIOR" --tests "$MAKOTO_READS"
  sh pending_faults/test.sh
  "$py" -OB dispatch_audit.py --reset-faults --controls --packet "$MAKOTO_PRIOR" \
    --reference "$MAKOTO_REFERENCE" --archive "$MAKOTO_PENDING"
  sh reader_checks/test.sh
  sh decode_bodies.sh --primitive-controls
  sh decode_bodies.sh --reader-controls
  sh branch_tables/test.sh
  sh branch_helpers.sh --portable
)
```

## Limits of the uninterrupted run

The repaired build, stock control without constant folding and
separate two-edit wrapper experiment each retired 20,069,979 instructions through PC `0x340000000`,
with the same 1,303,714,456 bytes of instruction observations, 96 output
bytes and all 33 boundary records. All 105 files, totaling 1,590,398,050
bytes, matched the recording companion. Use this command to check
the actual file contents. The [Makoto checker](recording_manifest/src/main.mkt)
authenticates a private copy of the ZIP, checks the member list and hashes
each file with a 32 KiB buffer. Build Kamotsu from this checkout and have
Info-ZIP `unzip` on PATH. Allow temporary space for the ZIP and the
105 uncompressed files. Set `recordings` to the original
`qualification-sail-20261221-recordings.zip`.

```sh
export KAMOTSU="$PWD/target/release/kamotsu"
sh "$d/recording_identity.sh" --recordings "$recordings" \
  --verify "$packet/arm64/continuous.json" --run "$work/corrected/run" \
  --run "$work/variant-fixed/run" --run "$work/variant-no-fold/run"
```

The uninterrupted A64 trajectory does not exercise the T16 counterexample or prove agreement on a
different initial state. A separate [condition experiment](thumb-condition.md)
finds a shared behavior in the Arm source and C outside IT blocks. The
compiler patch intentionally leaves that source unchanged.
