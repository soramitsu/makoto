# Windows contract receipts

Run `sh formal/native/s1_contracts/test.sh` from the repository root
with a Kamotsu built from this checkout, zip, jq and shasum.

The [S1 launcher](../../lean/audit/S1/host_call_audit.sh) runs the
`contracts` job. It binds each program to the reviewed release through
the independent Ukehi and Lean observations. The [Makoto checker](src/main.mkt)
supports the following operations.

* `stage NAME CORE OFUDA ZIP DIR` writes to an empty directory supplied
  by the caller. Function slots follow Core order. Each slot retains its
  receipts in obligation order. Example proofs are checked but consume no
  function slots. Defined programs have no counts file. Service routes have
  an empty counts file.
* `verify` takes the same arguments after the probes finish. It recomputes
  the table and compares the exact staged bytes, including the directory
  inventory. The launcher separately rechecks the release and observations.
* `member ZIP NAME` writes one member to stdout after checking the ZIP
  directory, size and CRC. The [Gate audit](../../lean/audit/S1/gate.sh)
  uses this for `gate.ofuda`. The limits for this command are 256 MiB for
  the archive and 64 MiB for the member.
* `unpack SERVICE ZIP EMPTY_DIRECTORY` writes the Ofuda to stdout.
  It checks each referenced receipt against its tagged digest before
  writing any file. Only the lowercase digest keys become file names.
  The [Files audit](../../lean/audit/S1/files.sh) checks the statements
  and original receipt bytes independently after this step.
* `stage-ordered NAME CORE UKEHI ZIP DIR` exports every public question
  in observer order, including service and example receipts. It checks
  the Core digest, definition and prelude identities, Ukehi rules, class,
  obligation ID and goal digest against the Ofuda in the same ZIP.
  The destination must be empty. The files are `ofuda` and
  `0.cert`, `1.cert`, ... in question order.
* `verify-ordered` takes the same arguments and compares the entire
  export byte for byte. Both commands print the target and build.
* `stage-core NAME CORE ZIP DIR` exports the same ordered files from the
  archive without a question observer. It checks the Core identity,
  package, Windows profile, rule version, summary, unique IDs and
  witness bindings. The order comes from the Ofuda. Lean checks that
  order against the goals it regenerates from the source.
* `verify-core` takes the same arguments and compares every exported
  file with the archive. Both modes print the target and build tag.
* `suite FILE` consumes ordered JSON rows of the form
  `[name,[target,build],bodyCount]`. It requires all 15 programs from one
  target and build and emits the expected verdict for each and the body
  totals. Echo remains outside the complete contract proof.

For scalar inputs, [std::zip](../../../std/zip.spec.mkt) indexes the
original archive. The checker reads stored or raw DEFLATE members through
[flate2](../../../libraries/flate2), validates lengths and CRC-32, and
recomputes the tagged evidence digest on the original bytes. It also
checks the proof base, goal and ID. No archive path is extracted to disk.
The reader accepts the single-disk ZIP32 format of the reviewed bundles.
It limits Core and Ofuda to 64 MiB each, the archive to 512 MiB and the
sum of decoded receipts to 256 MiB.

The test constructs independent receipts and exercises both archive
encodings. The [Lean probe](../../lean/audit/S1/WindowsContractsProbe.lean)
checks the actual program. Receipt staging alone establishes no contract.

## Replay public arithmetic receipts

Use the matching Core and observer files produced by the Windows release
run of [real_goals.sh](../../lean/audit/S1/real_goals.sh). Keep the checked
task-levels tree and the reviewed and provider archives from that run.

```sh
sh formal/lean/audit/S1/windows_receipts.sh \
  --work /tmp/windows-receipt-audit --inputs "$questions/inputs" \
  --reviewed "$reviewed" --provider "$provider" --checked "$levels"
```

The [launcher](../../lean/audit/S1/windows_receipts.sh) takes a fresh work
directory. It checks all 15 archives use one target and build, replays the
ordered receipts, and checks each input and export again. Its expected
report lists every successful obligation by package, ordinal and ID.

The [source theorem](../../lean/audit/S1/HostMixedReceiptSource.lean)
identifies each accepted claim in canonical Core and Ukehi inputs.
Arithmetic replay tries direct and interval witnesses on the exact
certificate bytes. It can drop unsupported premises and use proved facts
about sequence lengths. Exhausted searches, other selectors and missing
interval evidence remain open on this path. Rules v1 additionally retain
internal call laws. The audit does not replace the matching release
verifier or establish the remaining scheduler obligations.

## Paired Windows builds

The Windows comparison job runs the following staging command on the
reviewed and provider directories from the same workflow attempt. Each
directory contains `x86_64` and `aarch64` subdirectories. Use the matching
release executables for `KAMOTSU` and `MAKOTOC`.

```sh
audit=formal/lean/audit/S1
sh "$audit/windows_receipts.sh" --stage-pair --work /tmp/windows-stage \
  --reviewed "$reviewed" --provider "$provider"
```

Staging emits the Core of all 15 programs once, checks each archive and
compares the build tags within each architecture. It verifies the exported
files against the archives a second time. This step does not run Lean.

For the proof, supply the trusted `task-levels` tree from the same sources,
including the generated Echo rows and package definitions. The replay
rebuilds the dependency list with the Makoto layer planner and compares
the source files before using the corresponding checked Lean objects.

```sh
sh "$audit/windows_receipts.sh" --paired --work /tmp/windows-pair \
  --inputs /tmp/windows-stage/inputs --checked "$levels" \
  --reviewed "$reviewed" --provider "$provider"
```

To test the contracts independently of the archives, use the same
trusted tree and only the staged Core JSON files. This mode rebuilds
the import list for the [source theorem](../../lean/audit/S1/WindowsSourceVerified.lean).
The checker reuses verified Lean objects only after comparing their
sources with the current tree. The check requires no archive reader,
prelude file, printed Ukehi goals or certificates.

```sh
sh "$audit/windows_receipts.sh" --core-only --work /tmp/windows-core \
  --inputs /tmp/windows-stage/inputs --checked "$levels"
```

The [launch theorem](../../lean/audit/S1/WindowsLaunchCheck.lean)
gives one sufficient depth and step bound for all tests and the
total ordinary entry in each program at a fixed starting allocation index
and call input. The bound works for all host responses and allocation
oracles with sufficient fuel. The
[combined check](../../lean/audit/S1/WindowsAllLaunches.lean) covers
Gate's partial entry with a separate retry criterion and derives Echo's
startup, ordinary response or scheduler handoff from the same Core.
Its theorem also accepts public source goals independently of search,
given the same entry, scan and retry checks.

The [expected report](../../lean/audit/S1/DataCarrierRoutesProbe.expected)
lists the public and typed counts for each package. Typed counts include
the five internal rows, justified from the actual definitions. The
[implication](../../lean/audit/S1/WindowsSourceSound.lean) uses the
regenerated public claims independently of the proof search method.
The probe checks the 73 ordinary bodies and their 72 postconditions
across 30 bodies. A false Transfer result passes translation with the
same claim count and fails proof search. The probe also checks repeated
task entries, wrong proof routes, trailing input and a truncated file.
Run the paired check for release provenance.

[Entry validation](../../lean/audit/S1/WindowsSourceExecutionChecks.lean)
runs on both paths. The byte-only report counts the direct call tables
separately from the ordinary contract checks. The tables omit Echo
slots 7, 10 and 14. The contract checks cover 7 and 14, while 10 is
the service entry. A missing or changed entry fails the scan.

[The paired check](../../lean/audit/S1/WindowsSourceQualified.lean)
requires both target headers and the same regenerated claims. Each
[archive](../../lean/audit/S1/WindowsSourceArchive.lean) also suffices
independently for the source theorem. The [position check](../../lean/audit/S1/WindowsSourcePositions.lean)
matches every witness index on either side to a public claim, including
the original evidence bytes and their canonical replay. Gate additionally
checks swapped or duplicated targets, reordered or missing witnesses,
changed bytes and a missing prelude on either target.
[The source theorem](../../lean/audit/S1/HostMixedShutdownWindowsSource.lean)
states the implication from those goals to certification. The expected
report fixes the package order and all 847 claim pairs. Empty task lists
admit all drivers. Echo's entry at slot 10 uses the verified reference
service. The theorem is restricted to accepted programs and drivers.
[The joint theorem](../../lean/audit/S1/HostFuelWindows.lean)
uses the same entry, spawn targets and lock callbacks to replay
cooperative task controls. For a step budget of `B` it locates
the first terminal answer within `8 * B + 3` answers, preserving
the whole state under any further answers. The cases include
deadlock and rejected operations. This is a model of task control.
It does not establish that Windows follows the model. The probe
uses a scan depth of 64. It rejects a missing Echo entry, a missing
worker body and zero scan depth.

[Timed replay](../../lean/audit/S1/HostTypedClockPrefixWindows.lean)
imports the same paired checker. It covers completed host calls,
resource refusal with a live execution prefix and the distinct
service handoff. A scheduler conflict at a sleep is explicit.
Use [the Files probe](../../lean/audit/S1/HostTypedClockPrefixProbe.lean)
to check the fuel, step and depth boundaries.

The paired replay also checks the [Core, ordered base and certificate
digests](../../lean/audit/S1/HostTypedBindingsPair.lean), compares the
two build labels across the suite and runs the [constructor and launch
check](../../lean/audit/S1/HostTypedDetachWindows.lean) at the residual
entry. [The entry theorem](../../lean/audit/S1/HostTypedReleaseMain.lean)
uses the entry selected by Core. For both targets the reader compares
the prelude to `formal/lean/Makoto/Prelude.lean` and checks the rendered
definitions and goal statements against their release labels.

[The paired rule](../../lean/audit/S1/HostTypedProgramRelease.lean)
checks the [source rule](../../lean/audit/S1/HostTypedProgram.lean)
on those bytes. It checks frame preservation, variable scope and
the interpretation of the claims, including the 13 Ledger questions
with logical sequences. Run the transfer and scope tests in the
staged directory with the checked modules on `LEAN_PATH`.
[The execution check](../../lean/audit/S1/HostTypedMeaningProgram.lean)
uses the same definitions for calls in executable contracts. The
[shared-state proof](../../lean/audit/S1/HostTypedSharedMain.lean)
keeps the two worker handles connected to the published cells.
[The strict check](../../lean/audit/S1/HostTypedStrict.lean) also
requires the actual field comparisons in the five Echo clauses.
[The index check](../../lean/audit/S1/HostTypedIndexed.lean)
uses call arguments and the returned store. It checks the bounded
reads in each executable clause and preserves the lengths of the
exclusive slices. The [definition check](../../lean/audit/S1/HostTypedReadProgram.lean)
also checks guards on the active paths, including nonzero divisors,
and bounds on updates and subranges. [The separate reader](../../lean/audit/S1/HostTypedSingleSource.lean)
checks one archive at a time. Its probe takes the staging directory
itself. Run these tests on the same inputs.

```sh
lean -j1 -M6800 -s524288 -DwarningAsError=true --run \
  "$audit/HostTypedMeaningPacketProbe.lean" inputs
lean -j1 -M6800 -s524288 -DwarningAsError=true --run \
  "$audit/HostTypedCarrierScopeProbe.lean" inputs
lean -j1 -M6800 -s524288 -DwarningAsError=true --run \
  "$audit/HostTypedMeaningExecutionProbe.lean" inputs
lean -j1 -M6800 -s524288 -DwarningAsError=true --run \
  "$audit/HostTypedStatsProbe.lean" inputs
lean -j1 -M6800 -s524288 -DwarningAsError=true --run \
  "$audit/HostTypedStreamProbe.lean" inputs
lean -j1 -M6800 -s524288 -DwarningAsError=true --run \
  "$audit/HostTypedSpansProbe.lean" inputs
lean -j1 -M6800 -s524288 -DwarningAsError=true --run \
  "$audit/HostTypedHeightProbe.lean" inputs
lean -j1 -M6800 -s524288 -DwarningAsError=true --run \
  "$audit/HostTypedSpecProbe.lean" inputs
lean -j1 -M6800 -s524288 -DwarningAsError=true --run \
  "$audit/HostTypedIndexProbe.lean" inputs
lean -j1 -M6800 -s524288 -DwarningAsError=true --run \
  "$audit/HostTypedDemandProbe.lean" inputs
lean -j1 -M6800 -s524288 -DwarningAsError=true --run \
  "$audit/HostTypedDemandClosureProbe.lean" inputs
lean -j1 -M6800 -s524288 -DwarningAsError=true --run \
  "$audit/HostTypedDemandRootProbe.lean" inputs
lean -j1 -M6800 -s524288 -DwarningAsError=true --run \
  "$audit/HostTypedSingleProbe.lean" .
```
For file, order, definition and entry controls, run the following in the staged
directory with the same Lean environment.

```sh
lean -j1 -M6800 -s131072 -DwarningAsError=true --run \
  "$audit/HostTypedBindingsProbe.lean" inputs x86_64 aarch64
lean -j1 -M6800 -s131072 -DwarningAsError=true --run \
  "$audit/HostTypedDefsProbe.lean" inputs x86_64 aarch64 Prelude.lean
lean -j1 -M6800 -s131072 -DwarningAsError=true --run \
  "$audit/HostTypedMainProbe.lean" inputs
```
Archive provenance and operator approval remain separate checks.
