# Security and execution state in the Arm translation announcement

This extension to [the register audit](ADDRESS-REGISTERS.md) computes
`CurrentSecurityState()`, `ELUsingAArch32(EL2)` and
`ELUsingAArch32(EL3)` from one physical snapshot. No security answer,
execution mode or guarantee of a successful query is supplied. The
historical packet remains unchanged.

## Result

The generated module `SecurityTables.lean` uses namespace
`NiuePay.ArmSecurity`. Its `values` theorem identifies the regime,
VMID, ASID, CnP and ordered physical reads on success. Fields the model
leaves unspecified retain their previous symbolic representation.
`monitored` equates the current Sail and current generated C wrapper
observations for any monitor of the register reads, even one that fails
or changes its own state. `closed` and `physicalRun` discharge those
read callbacks and compare both wrappers to the historical wrapper.
The latter also uses the same RME bit for the wrapper's granule check.
`outcome` gives the result when all remaining event handlers succeed.
These results concern the projected announcement and wrapper events.

The caller supplies the virtual address and the access descriptor's
requested EL. The independent current EL comes from `PSTATE.EL`.
`accdesc.ss` is passed through separately. The chosen Arm implementation
always has EL2 and EL3, and enables AArch32 only at EL0. Both queried
execution modes therefore return false. Each still evaluates
`IsSecureBelowEL3`, scanning AA64EL0 through AA64EL3 to the first true
bit, then fetching SCR_EL3 or SCR. Both legacy TTBR banks select their
nonsecure backing register. The `routing` theorem rules out EL30.

Exactly one security query can be reached, as the first regime read
when the requested level is EL0. Only two assertions can fail there.

| Physical condition | Failed assertion in v8_base.sail |
| --- | --- |
| RME is off, current EL is 2 and EL2 is disabled | `SecurityStateAtEL` at 4136.39 |
| RME is on, current EL is below 3, SCR_EL3.NSE is 1, SEL2 is present and SCR_EL3.NS is 0 | `Unreachable` at 4096.16 |

EL2 is enabled when generic SCR.NS is set, or when SEL2 and SCR_EL3.EEL2
are both set. Under RME, absence of SEL2 forces effective NS high. Repeated
queries of RME and SEL2 remain visible. The known-mode assertion at
3453.16 succeeds in both queried modes. A failed assertion means there is
no normal result. The `counterexample` theorem exhibits a snapshot where
the previous wrapper succeeds and the current wrapper fails, even with
all unrelated handlers silent. These are unrestricted snapshots. The
proof makes no claim that such a state arises from a particular reset.

## Binding and checks

[The reader](translation_tables/src/paths.mkt) selects complete functions in Arm
`329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8` and its Sail 0.19 emission
`ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748`.
The same C bytes and prior observations are required by the register
audit. The new inventory records 40 Sail and 31 C sections, including
the six existing parent routines and their ten call sites. It checks
all 32 ProcState fields, 33 AccessDescriptor fields, the tuple layout,
three SCR field getters and the exact assertion locations. The direct
wrapper inputs are checked separately from the security tree.

The language front ends independently parse all eleven functions
per language. A shared explorer runs the three entry calls on each.
It follows forward transfers, tuple assignment, ordered match arms,
eager arguments, short-circuit tests and failed assertions. Unrecognized live operations are rejected.
Repeated reads fork independently, including inconsistent answers.
Exploration reaches 42 of 90 lowered Sail instructions and 220 of
514 lowered C instructions. These counts include generated jumps,
unused cleanup and branches for unsupported configurations. Complete
bodies are hashed. The result is two three-node mode trees and a
99-node security tree for each language.

* [ArmSecurity](ArmSecurity.lean) checks mode programs, register field
  extraction and the security policy. Kernel reduction checks all 512
  combinations of current EL and seven Boolean observations for each
  security tree. The physical interpretation then correlates those
  observations, including repeated reads.
* [ArmSecurityEffects](ArmSecurityEffects.lean) expands all remaining
  register callbacks into physical reads and identifies exactly when a
  security assertion can affect the result.
* [ArmSecurityFlow](ArmSecurityFlow.lean) composes the result with
  the eight prior address modules. The generated module instantiates
  both sides on the extracted inputs. The 12 modules expose 114 checked
  conclusions, including 41 new ones. Each module runs through Lean
  4.30.0 and leanchecker in a new directory. The conclusion list permits
  only the recorded subsets of propext, Classical.choice and Quot.sound.

[The native control](security_trials/src/unit.mkt) selects 30 original C function
bodies with the pinned Sail C runtime and GMP. It enumerates all 4,096
combinations of current EL, RME, SEL2, four AA64 flags, SCR_EL3.NSE,
SCR_EL3.NS, SCR_EL3.EEL2 and SCR.NS. It checks both mode results, generic
SCR.NS, EL2 enablement and the security result against the recovered
program. At each real process exit it checks status and exact diagnostic,
then restarts at the next input. The observed counts are 1,286 secure,
1,338 nonsecure, 576 realm, 512 root, 192 disabled and 192 invalid tag.
This test checks results and exits. The reader and Lean proofs account
for the order of reads.

[The negative controls](security_trials/src/controls.mkt) change 23 Sail and 28 C
fragments before applying any whole-file digest check. Of these, 28
change the observations and 23 are rejected by the reader. Ten additional
controls reject malformed tree and field encodings. Lean rejects an
incorrect NSE offset, a missing mode read and a constant security value.

## Port comparison

The [Makoto trial reader](security_trials/src/trials.mkt) computes the
process start indices from the Sail decision trees. It checks the exact
stdout, stderr and exit status of each process. The independent C
control still runs the original selected routines. The
[replay driver](security_replay.sh) stages files, invokes the toolchain and
relays the replies of the [operational reader](translation_tables/src/paths.mkt)
and the witness generator.
The portable test uses jq and a matched Kamotsu and Makotoc from this
checkout. It replays the measured [process responses](security_trials/tests/runs.jsonl)
without running the model.

```sh
d=formal/native/reconciliation
sh "$d/security_trials/test.sh"
```

The two drivers produced identical 74,283-byte C units on controlled
inputs. All 385 process starts, 4,096 decisions and the transcript
digest matched. The readers rejected 18 changes to the results and
diagnostics. All 51 source mutation outcomes matched, with 27 changed
observations and 24 refusals on this derivative. Both readers also
rejected the ten malformed inputs and eleven archive edits.

The comparison used a private derivative of the
[register comparison model](ADDRESS-REGISTERS.md). It adjusted assertion
locations and temporary names, omitted the extra exhaustive-match
failure and supplied a separate test fragment for the unavailable
translation caller. The archive controls used local comparison hashes,
stand-ins for the three imported tables and expected conclusion logs.
The register and security witnesses were regenerated. The controlled
archive did not run Lean or authenticate the historical packet.

The shell driver was compared with the Python driver on the same
kind of controlled inputs, this time with Lean 4.30.0, leanchecker and the
compiled C unit. The observations, the security and native records, the
twelve modules and their axiom reports were identical. The manifests differ
only in the reader identities. Each driver rejected eleven changes to the
evidence, and the shell driver accepted the issued form of the packet that
the Python driver wrote. The [path reader](translation_tables/README.md) and
the Python reader also agreed on the outcome of 1,800 random word changes,
except for 14 that ended the Python reader with an internal error and are
refused now.
The historical packet is not available here and remains to be replayed.

## Reproduce

Use the new Arm tree, freshly generated C, runtime library, Lean bin
directory and observations from [the register audit](ADDRESS-REGISTERS.md).
The native control needs Clang with GNU C extensions and GMP. The
recorded run used Apple Clang 21.0.0 on arm64 with GMP 6.3.0 from
Homebrew's Apple Silicon prefix.
Omit `--gmp` if the compiler already finds GMP. Use a fresh output path.

```sh
d=formal/native/reconciliation
nice -n 14 sh "$d/security_replay.sh" \
  --source "$new" --model "$c" --library "$build/lib" \
  --observations "$work/projection/observations.json" \
  --compiler /usr/bin/clang --gmp /opt/homebrew --lean-bin "$leanbin" \
  --out "$work/arm-security"
```

The output contains the prior observations, new projections, C test
summary, all twelve Lean sources, axiom logs and a manifest. The
manifest binds the reader sources. Build Kamotsu from this checkout.
The [pinned reader table](security_packet/readers.json) records
both the 15 issued identities and the 73 current inputs. The issued
list comes from `readers()` at revision
`64e4720f601cfe9b1cdb5d10cfa16793a8ed0f7b9fe89b3fdd8d13af2c5cb56a`.
The current list includes the [register readers](register_tables/README.md),
the [path checker](register_paths/src/main.mkt), the
[translation readers](translation_tables/README.md), the
[trial reader](security_trials/src/main.mkt), the
[callback reader](emulator_readback/src/main.mkt), their templates, the
[C inventory](compiler_views/src/inventory.mkt) and the shell drivers. As in
the original audit, the digest declarations of the driver are normalized
before hashing. The [packet reader](security_packet/README.md) explains how
to renew the table after a change.

Set `issued` to the original packet directory. The default mode requires
the exact historical manifest bytes and validates every current reader.

```sh
sh "$d/security_replay.sh" --bundle "$issued" --controls
```

The fresh build above records the current reader identities. Select them
explicitly to check that build offline. The checker verifies canonical
bytes, both reader sets, and the full original manifest digest after
replacing only the `readers_sha256` field with the issued list. Any
other change, including a changed file digest, fails the comparison.
Neither command executes archived code.

```sh
sh "$d/security_replay.sh" --bundle "$work/arm-security" --current
sh "$d/security_replay.sh" --bundle "$work/arm-security" --current --controls
```

## Boundary

The proof assumes fixed, initialized registers and feature storage of
the declared widths during the announcement, separate private scratch,
successful allocation and the register audit's runtime interpretation.
For the `physicalRun` and `outcome` specializations, the RME bit must
remain unchanged until the post-walk granule test. The more general
`closed` theorem permits an independent value at that test. The restricted readers,
their lowering to finite programs and the linkage to actual source
bytes remain trusted. The native control also relies on Clang, GMP and
the host runtime. The old wrapper table comes from the pinned prior
observations. The cold run rechecks the current wrapper, register,
runtime, callback and context projections. Offline checking revalidates
recorded evidence without rerunning Lean or the C compiler.

Access type, the SPE observations, address walk, debug and granule
outcomes remain explicit inputs. An exception remains a visible event.
The security assertion failures use absence of normal return, without
modeling process teardown. The results leave memory effects outside
the register and wrapper projections, other EL mode queries, other
implementations and general Sail-to-C equivalence open. See the
[source notices](REGISTER-SOURCE-NOTICES.txt).
