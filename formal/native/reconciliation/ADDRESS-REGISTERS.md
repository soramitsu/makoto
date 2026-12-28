# Register reads in the Arm translation announcement

The [register reader](translation_registers.py) refines the 32 selector
rows and 80 payload rows in [AddressContext](AddressContext.lean).
[AddressRegisters](AddressRegisters.lean) proves register origins and
ordered effects for arbitrary snapshots. The generated `RegisterTables`
module checks both programs against the same specification and applies
the proofs to the two extracted context tables.

## Replay

Use absolute paths to the pinned old and new Arm source trees, the
compressed historical snapshot, the freshly generated C translation
unit, the Sail 0.19 build directory and the extracted evidence. Set
`bundle` to the base proof bundle, `packet` to the directory containing
`arm64/replay`, and `leanbin` to the directory with Lean 4.30.0 and
leanchecker. Use the Python 3.12 environment for the emulator comparison
as `py`. Both output directories must be new.

```sh
d=formal/native/reconciliation
export KAMOTSU="$PWD/target/release/kamotsu"
"$py" -OB "$d/regenerated_projection.py" --old "$old" --new "$new" \
  --snapshot "$snapshot" --model "$c" --library "$build/lib" --bundle "$bundle" \
  --step-inputs "$packet/arm64/replay" --complete --out "$work/projection"
python3.12 -OBS "$d/regenerated_replay.py" --bundle "$bundle" \
  --lean-bin "$leanbin" --jobs 1 --observations "$work/projection/observations.json" \
  --out "$work/replay"
```

The 162,046,875-byte C file has SHA-256
`ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748`.
The canonical JSON for the `registers` entry in `observations.json` has
SHA-256 `9519c2e3913b2b46c26520354a7793e01d7d61f0df8e7d711cf3171fc0c569ab`.
The entry contains 67 Sail sections,
169 generated C sections and the [GMP runtime checks](register_runtime.py).
Sections include declarations and storage management. The C inventory
contains 41 register-path functions, including 20 field getters. Four
caller hashes per language bind the 14 direct getter sites and the VMID
call to the same TLB builders used by the context reader. Startup and
finish checks cover 93 disjoint managed cells in those four builders and
16 other functions. The runtime check covers 19 functions and 11 header
declarations. The projection exercises 22 Sail, 31 generated C and nine
runtime mutations. The two register modules report 32 and 10 conclusions
in `reports.json`.

## Values and effects

| Observation | Origin |
| --- | --- |
| EL1 ASID and CnP | TTBR0 or TTBR1 bank, secure only when EL3 uses AArch32 and the security query yields Secure. The entire low 64 bits replace the backing register's low half. |
| EL2 ASID and CnP | TTBR0_EL2 retains the backing register's bits 63–48 and 0. HTTBR replaces only bits 47–1. TTBR1_EL2 is read directly. |
| EL3 CnP | TTBR0_EL3 bit 0. |
| Selectors | TCR A1 bit 22, AS bit 36, VA bit 55 and FEAT_TTCNP slot 82. A narrow ASID retains bits 55–48. |
| VMID | Zero if EL2 is disabled. If enabled, use VTTBR bits 63–48 when EL2 uses AArch64, FEAT_VMID16 is set and VTCR_EL2 bit 19 is set. Otherwise zero-extend bits 55–48. |
| Host | The [mode paths](register_modes.py) test FEAT_VHE, EL2 execution state, EL2 enablement and HCR_EL2 bit 34. EL0 additionally tests bit 27. EL2 enablement uses the selected SCR NS bit and the secure EL2 extension path through SCR_EL3 bit 18. |

The default implementation fixes HaveEL at true. This discharges the
SCR reader assertion and rules out the secure-only fallback. The
feature reader checks the 258 constructors, their generated ordinal
function and indexing of the 259-entry Boolean vector. The compiler
emits 257 guards and a final unguarded arm for the last constructor. The runtime
proof handles unsigned wrap in `n - (m - 1ul)` at zero, each set or clear
in the update loop, normalization, narrowing and the single VA bit test.

* `decoded` gives the same payload values, unknown markers and ordered
  register actions on both sides. A masked-off input can still generate
  a read. In particular every TTBR0_EL2 read fetches HTTBR.
* `paired` permits a shared monitor to update state or fail at an
  observed action. It preserves repeated and short-circuited reads.
* `frame` requires only the residual calls to preserve the selected
  view on success. `crossRevision` additionally requires those calls
  to succeed without changing the monitor in order to recover the
  historical wrapper trace. The residual calls are CurrentSecurityState
  and ELUsingAArch32 at EL2 and EL3.

## Boundary

The Python readers and their correspondence to the projected operations
remain trusted. Lean checks the projections and their consequences.
Assume consistent execution-state and security answers during one
announcement, a fixed initialized register snapshot of the specified
widths, and separate live scratch storage and return destinations.
The runtime model assumes the usual nonnegative GMP operations, LP64
conversions, successful allocation and a single nonreentrant caller.
Unknown context fields remain symbolic. Address walks, protection checks
and other wrapper events retain the [address-flow](AddressFlow.lean)
interface. These results do not establish general C memory safety,
whole-machine equivalence or correctness of the Sail compiler.

[Source notices](REGISTER-SOURCE-NOTICES.txt) cover the recognition templates.
