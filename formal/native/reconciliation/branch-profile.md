# Disabled branch recording and profiling

The [profile projection](profiled_branches/src/lower.mkt) follows the three calls
from `BranchTo` and `BranchNotTaken` into `BRBEBranch`, `SPEBranch` and
`SPEBranch__1`. The [guard projection](profiled_branches/src/tables.mkt) evaluates
`BranchRecordAllowed`, `ProfilingBufferEnabled`,
`StatisticalProfilingEnabled` and `StatisticalProfilingEnabled__1`
on the non-secure AArch64 EL0 profile used by the probe.

## What the projections establish

The [path interpreter](BranchProfile.lean) records ordered queries,
argument forwarding and validity writes. The actual target and
condition stay symbolic. Ordinary tags exclude exception and ERET.
The wrapper must pass its four arguments in order and supply a false
ISB flag. On the disabled path, the proof establishes the following
behavior for every incoming pair of validity flags.

* `BRBEBranch` asks whether recording is allowed at the current EL.
  A negative answer skips the filter and the entire record update.
  The only represented write is `__last_branch_valid = false`.
* An untaken sample skips the PBT read, calls the enable guard once
  and leaves both flags alone. A taken sample reads PBT and always
  clears `SPESamplePreviousBranchAddressValid` on the disabled path.
  It asks the enable guard twice when PBT is set and once otherwise.
  Neither direction requires an assumption about the input flags or
  a sample already in flight.
* The two guard responses can be independent. `guards` characterizes
  exactly when the sample projection returns. The second response
  must be false. The earlier response must be false only when that
  query is reached. Attempts to enter the active recording or sampling
  body stop the projection. A stopped path gives no conclusion about
  the original enabled behavior.

[The guard interpreter](BranchProfileGuards.lean) derives both negative
answers. It uses the EL0 feature and register observations checked by
the probe. EL3 and SPE are present, both current-level AArch32 queries
are false, and PAUSED, SBRBE and PMBLIMITR.E read zero. The branch
record guard returns before the security-state query. The buffer
guard returns without reading PMBSR.S, regardless of which of the
three supported security owners is selected, the owner's execution
state, RME and the two effective security bits. The 48 cases are
checked separately for each language. The two sample queries may see
different owners. The guard proof also checks equality of the four
Sail ranges and generated masks and shifts for arbitrary word values.

The generated `BranchProfileCode` and `BranchProfileGateCode` modules
specialize the proofs to the projected instructions. The first has
29 Sail and 117 C instructions. The second has 43 Sail and 238 C
instructions in the canonical programs. Fresh C yields 116 and 237
respectively. Sail 0.19 omitted a failure call after an unconditional
jump in each of `SPEBranch__1` and `ProfilingBufferEnabled`. The reader
checks that no edge can reach that stop, deletes it from the archived
program, adjusts every crossing displacement and compares all remaining
instructions to the fresh projection. Lean runs the canonical programs
with both stops retained.

A region excluded by a guard is represented by a stop.
A jump into its interior also stops. Every supported branch to a
cleanup or return label retains the destination of the generated C.
The four Lean modules check 48 named conclusions, including 24
refusals derived by editing source, reparsing it and checking the
resulting changed instruction. The caller theorem composes the
profile interpreter with the [existing branch program](BranchInterpreter.lean).

The [PBT proof](BranchProfileBits.lean) runs the existing symbolic
reader on the archived `zIsZero` body and reads the Sail definition
from the same checked helper table. For every register word,
scratch index and projected state, the selected bit, one-bit
conversion, zero comparison and projected primitives agree. The
runtime model masks the fixed-width value, sets the length and
compares individual bits to the corresponding bits of a zero word.
The probe checks the same seven complete runtime helper definitions
in both pinned `sail.c` files. This fifth module checks eight more
conclusions, including controls that change the comparison operand
and conversion width.

## Reproduction

Run `sh formal/native/reconciliation/profiled_branches/test.sh` for the
[path and guard fixtures](profiled_branches/README.md), including both
Lean source digests, 24 projected edits and 26 refusals. Set
`PROFILE_LEAN_BIN="$LEAN_BIN"` for a separate Lean 4.30.0 and leanchecker
run of the closed path and layout theorems. Checking the three theorems
that call into the branch machine requires the full archive.

Use a Kamotsu built from this checkout, the pinned Python environment
from the branch replay, the matching Sail runtimes and a native Apple
ARM64 build environment.
Set `snapshot` to the original compressed `armv9.c.gz`, `model` to the
fresh `armv9.c`, and `oldlib` and `newlib` to the respective runtime
directories. Set `gmp` to the GMP prefix. Run from the checkout root.

```sh
d=formal/native/reconciliation
out=$(mktemp -d)
python3.12 -OB "$d/regenerated_run.py" --branch-profile --old --model "$snapshot" \
  --runtime "$oldlib" --gmp "$gmp" --out "$out/profile-old.json"
python3.12 -OB "$d/regenerated_run.py" --branch-profile --model "$model" \
  --runtime "$newlib" --gmp "$gmp" --out "$out/profile-new.json"
```

The [Makoto reader](branch_trials/src/main.mkt) checks seven runtime
definitions, the enum and register declarations, observed values and
archived input digests. The standalone command
`sh formal/native/reconciliation/branch_trials/test.sh` checks small
fixtures for both profiles and rejects altered register and report fields.

The [probe](branch_profile_probe.c) exercises 320 record calls, 768
wrapper calls and 768 direct sample calls. It varies both incoming
flags, conditional and taken flags, PBT, in-flight status, branch
kind and two target values. It checks that the record helper changes
a flag in 160 cases and each sample helper changes a flag in 192.
It also checks the PC, branch state, previous address, sample class,
subclass, events and key control inputs. The record helper excludes
reset and untaken cases in accordance with its caller.

In the original qualification, independent compilations matched on all 3,712
calls. Each probe also reproduced the respective machine object
digest from the trajectory run. Both started from BRBFCR_EL1 and
PMBLIMITR_EL1 zero, MDCR_EL3 `0x10000000` and PMSIDR_EL1 `0x103604f`.

The optional `--trusted-object PATH` uses a local compilation adjacent
to a byte-matched `armv9.c` and records that trust decision. Replace
`--gmp "$gmp" --out FILE` with `--check-report FILE` for an offline
comparison of source identities and observations. Check the packet
digest separately to authenticate the report. Offline comparison
does not execute C or establish its compilation history.

The [paired projection](regenerated_projection.py) checks the old
and new `v8_base.sail`, archived C and pinned fresh C. It requires the
[binding ledger](regenerated_binding.py) for renamed C helpers and
their scratch lifetimes. The [proof replay](regenerated_replay.sh)
regenerates both Lean inputs and runs Lean 4.30.0 and `leanchecker`.
The four complete gate bodies and the four accessor bodies are
checked against the archive as well.

For a separate check set `archive` to the decompressed snapshot and
`before` and `after` to the old and fresh `src/v8_base.sail` files.

```sh
python3.12 -OB "$d/regenerated_binding.py" --archive "$archive" \
  --old-base "$before" --new-base "$after" --model "$model" --controls
```

This compares 56 selected C definitions, 932 scratch cells and 55
assertion locations. The fresh output has 2,584 renamed identifiers.
The checker compares C tokens after renaming, disregarding spacing
and comments. It checks 12 removed failure calls and four `else if`
rewrites. Each rewrite preserves both arm scopes and has an empty
surrounding block apart from the complete conditional. The final
`zExtendReg` arm omits the UXTX comparison. The checker requires the
same eight enum cases in both translations and checks all preceding
dispatch tests. That comparison assumes the input is a declared
`zExtendType` value. The buffer helper has an additional removed
failure call covered by the guard check.

## Remaining assumptions

The statement readers, C name bindings, helper selection and
connection from files to Lean terms are external. The model assumes
that subordinate feature, level, owner and implementation-defined
queries return without observable effects. The three Sail
`__IMPDEF_boolean` results for ERET, exception and ISB are unused on
the supported paths. The seven runtime definitions are modeled
by hand. Reads of ordinary control fields, GMP operations and
unsigned shifts use their specified semantics. The owner must be
Secure, NonSecure or Realm. The probe checks the resulting guard
answers, leaving this owner restriction as an assumption. The caller
excludes the UNKNOWN branch request. The proof does not derive
initialization, preservation of the profile over the whole machine,
enabled profiling, runtime allocation, compiler correctness or general
Sail and C equivalence.
