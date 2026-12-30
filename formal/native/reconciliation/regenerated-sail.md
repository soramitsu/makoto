# Regenerating and checking the Arm emulator

## Findings

Sail 0.19.0 compiled all the default Arm v9.4-A sources at
`329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8`. The translation unit is
162,046,875 bytes. Its SHA-256 is
`ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748`.
The packet includes this exact file alongside the upstream notices in
`toolchain/arm-v9.4-a`. The [archived model](branch-helpers.md) was
generated for a different revision. The newer model writes the branch
type on both the hint and reset paths. The [native probes](branch_trials/probe.c)
confirmed agreement with the newer rule on 1,308 cases. The archived
model differed on all 633 taken cases.

The [four native runs](regenerated-run.md) reached the same terminal
PC (`0x340000000`) and 96-byte result. Each produced identical
instruction packets over 20,069,979 steps. The two uninterrupted
branch streams differ in the kind field at 20,068,072 of 20,069,980
positions. The taken flag and both validity bits agree everywhere.
The newer run starts at `RESET` and ends at `RET`. The older model
records `DIRCALL` at both endpoints. This is a counterexample to
full branch-state equality across revisions.

The [Makoto inventory](compiler_views/src/inventory.mkt) indexes 14,632 old and
15,373 new C definitions with names beginning with `z`. Of 14,630
common names, three differ only in presentation and 10,327 match after
consistent local renaming within a function. The other 4,300 have
further token differences. There are two removed names and 743 added
names. This is a file census, with no claim that unmatched bodies are
unreachable. It does not cover every C macro or prove equivalence of
the two revisions. Of 147 selected C definitions the following are
the results before applying any semantic reader.

| Group | Selected | Renumbered | Other differences |
| --- | ---: | ---: | ---: |
| Tables | 6 | 0 | 6 |
| Decoders | 62 | 25 | 37 |
| Execution | 35 | 18 | 17 |
| Branch profile | 11 | 4 | 7 |
| Helpers | 30 | 14 | 16 |
| System | 3 | 1 | 2 |

The [inventory test](compiler_views/test.sh) exercises selection,
whole-model classification, renaming and failed captures. Build Kamotsu
from this checkout and run `sh "$d/compiler_views/test.sh"`.
The [host bindings](regenerated_tokens.py) pass complete function bytes
to Makoto. The reader uses `std::c_tokens::numbered_pairs` to track each
name's first use. The helper reader then checks the renamed body against
the original tokens, preserving comments and spacing in the rewrite.

The [handler reader](sail_handlers/README.md) independently rebuilt the
inputs of the instruction proofs from the new C. Both handler runs
use the newer `instrs64.sail`. The preflight separately compares
the reached bodies to the earlier revision. It checked 1,036
numbered clauses, the relative branch offsets, the decoded requests
at 971 sites and the 1,455 symbolic paths for 808 distinct requests.
The emitted decoder, instruction, memory and branch programs matched the
previous Lean inputs byte for byte. The mask and argument projections
exclude the 37 exception predicates and the extra predicate in clause
661 at the measured sites. The memory checks covered 288
alignment cases and 2,560 transfer cases. The scratch checker recovered
1,194 integer and 489 bitvector cells. The [branch probes](branch-profile.md)
and [register paths](ADDRESS-REGISTERS.md) use intersecting sets of
functions and cells. These coverage numbers cannot be added.

The [table reader](sail_arguments/README.md) checks the exact exit layout
appropriate to each compiler. The newer C leaves the terminal label
but omits the failure call after the unconditional exception exit.
The nested single-case relative decoders retain their failure calls.
Both readers check physical miss targets, mask construction, fallback
and return paths. The six tables rejected 24 edits to bindings, jumps,
exception creation and finalization. Four storage edits were also rejected.
Each table clause uses two distinct `sail_int` cells for a copy from
the input tuple and the numerical `SEE` limit. The reader binds all
2,072 cells per model to clause and role, with initialization, local
resets, uses and reverse-order destruction. It checks the model hooks
and rejects references elsewhere. This checks structure and separation.
It assumes the runtime implements its allocation and integer operations.

The separate [helper comparison](regenerated_binding.py)
checked 56 bodies, 2,584 name changes, 932 distinct scratch cells and
55 relocated assertions. The 15 rejection cases include changes to
reachable labels and scope, a new path into an omitted failure call,
and a missing extension arm. The final arm of `ExtendReg` assumes
a valid extension enumerator.

## Recheck from the packet

Run in the source tree matching `changes.patch`. The packet includes
the two source trees, original upstream source archives, old snapshot,
regenerated C, proof data and logs. Check the packet ZIP digest first.
Use the [recording guide](regenerated-run.md) for the raw native runs.

```sh
d=formal/native/reconciliation
export KAMOTSU="$PWD/target/release/kamotsu"
sh "$d/regenerated_archive.sh" --packet "$packet"
PYTHON="$py" sh "$d/regenerated_archive.sh" --packet "$packet" \
  --reextract --recordings "$recordings"
```

The [native archive reader](sail_archive/README.md) matches source
and artifact digests. The first command also rechecks saved proof
inputs. Both commands use jq and Info-ZIP. The second also reads both Arm and Sail revisions,
stages the 0.19 library in a temporary directory and recomputes the
projections, C inventory and both handler reports. It uses the Python
dependencies from [the native replay](regenerated-run.md), including Z3.
The `--recordings` argument points to the separate ZIP and verifies
its hash and manifest. Neither command executes archived objects or
replaces a fresh Lean or emulator run.

## Build inputs

Start from the repository root. Set `packet` to the extracted
`qualification-sail-20261221` directory. The [preflight](sail-preflight.md#local-replay)
also describes preparing both revisions from the upstream repositories.

```sh
work=$(mktemp -d)
old="$packet/inputs/old/arm-v9.4-a"
new="$packet/inputs/new/arm-v9.4-a"
releases="$packet/inputs/releases"
snapshot="$new/snapshots/c/armv9.c.gz"
unzip -q "$packet/base.zip" -d "$work"
bundle="$work/qualification-field-20261220"
d=formal/native/reconciliation
```

Use an isolated opam switch. This qualification used opam 2.6.1, OCaml
5.2.1, Sail 0.19.0 and Z3 5.5.0 on Apple ARM64. `toolchain/arm.export`
lists the exact switch packages. Point `solver` at the Z3 executable,
`py` at the Python 3.12 environment described in the [native
comparison](regenerated-run.md), and `leanbin` at the directory with
Lean 4.30.0 and `leanchecker`. Use the platform Clang for native runs.

```sh
export OPAMROOT="$work/opamroot"
opam init --bare --no-setup -y
opam switch create arm ocaml-base-compiler.5.2.1 -y
opam switch import --switch=arm "$packet/toolchain/arm.export" -y
op="$OPAMROOT/arm"
build="$work/build"
export KAMOTSU="$PWD/target/release/kamotsu"
sh "$d/regenerate_sail.sh" --arm "$new" \
  --release "$releases/sail-0.19.tbz" --sail "$op/bin/sail" \
  --plugins "$op/share/libsail/plugins" --z3 "$solver" --out "$build"
c="$build/arm-v9.4-a/c/armv9.c"
```

[The build script](regenerate_sail.sh) requires a new destination,
`realpath`, `bzip2`, and Kamotsu built from this checkout. It launches
the caller's compiler and solver. The [Arm reader](arm_sources/src/main.mkt)
expands the two pinned Makefile recipes without running make. The
[generation reader](sail_generation/src/main.mkt) checks the selected
command, versions, tool hashes and staged library. It reconstructs the
input report after the build and compares it to the original bytes before
publishing the model identity. Set `ARM_SOURCES` and `SAIL_GENERATION`
to absolute paths of the matching readers to reuse prebuilt binaries.

[The Makoto library reader](sail_library/src/main.mkt) checks the
compressed bytes before invoking `bzip2` on a private copy. It checks
the decompressed identity and reads the regular files under
`sail-0.19/lib/` with `std::ustar`. To repeat just the staging check,
run `MAKOTO_SAIL019="$releases/sail-0.19.tbz" sh "$d/sail_library/test.sh"`
with Kamotsu from this checkout. Set `SAIL_LIBRARY` to the absolute path
of a previously built reader to reuse it across invocations.

The build checks the 22 ordered inputs and the Makefile, stages 123 library
files from the release, and checks the resulting
compiler library path. This run placed all ten shipped plugins on the search
path because the Arm sources contain options for other backends. Loading
only the C plugin failed on `-lem_extern_type`. The compiler sees a new
home directory, a separate temporary directory, a fixed solver, no
prior query cache and an empty C output directory. The C arguments come
from the default Makefile target. The driver rechecks tool, plugin,
library and Arm input hashes after the compiler exits. The locally built
compiler, solver, dynamic libraries and OS remain trusted. The recorded
executable hashes identify this run. Rebuilding a toolchain can produce
different executable bytes.

## Replay the projections

Use Kamotsu built from this checkout. The [Makoto reader](recorder_checks/src/main.mkt)
checks the boot and dispatch imports, tokenizes each branch enumeration
and the recorder, and regenerates the Lean witness from the saved tokens.
The [proof inventory](recorder_checks/proofs.json) lists the declarations
and expected axiom groups for the callback modules. Projection and
replay invoke the checker through the [token reader](regenerated_tokens.py).
Replay checks the digest of the 23-entry inventory.

Set `bundle` to the `qualification-field-20261220` directory inside
`base.zip`. The following commands read the complete generated C and
write fresh files. Use absolute paths for local inputs and outputs.

```sh
gzip -dc "$snapshot" > "$work/archived.c"
"$py" -OB "$d/regenerated_projection.py" --handlers --bundle "$bundle" --new "$new" \
  --old --model "$work/archived.c" --out "$work/handler-old.json"
"$py" -OB "$d/regenerated_projection.py" --handlers --bundle "$bundle" --new "$new" \
  --model "$c" --out "$work/handler-new.json"
export KAMOTSU="$PWD/target/release/kamotsu"
"$py" -OB "$d/regenerated_projection.py" --old "$old" --new "$new" \
  --snapshot "$snapshot" --model "$c" --library "$build/lib" --bundle "$bundle" --complete \
  --step-inputs "$packet/arm64/replay" \
  --out "$work/projection"
sh "$d/regenerated_replay.sh" --bundle "$bundle" \
  --lean-bin "$leanbin" --jobs 4 \
  --observations "$work/projection/observations.json" --out "$work/replay"
sh "$d/branch_readback/test.sh"
sh "$d/emulator_readback/test.sh"
MAKOTO_TEST_REGENERATED="$work/replay" MAKOTO_TEST_SAIL_C="$c" \
  "$py" -OB "$d/regenerated_tokens.py" --controls
python3.12 -OBS "$d/regenerated_binding.py" --controls \
  --old-base "$old/src/v8_base.sail" --new-base "$new/src/v8_base.sail" \
  --archive "$work/archived.c" --model "$c"
export MAKOTO_ARM94="$new" MAKOTO_ARM94_OLD="$old"
export MAKOTO_SAIL019="$releases/sail-0.19.tbz"
for package in arm_sources sail_library sail_generation
do
  sh "$d/$package/test.sh"
done
```

The last three commands check staging, both compiler argument lists and
the reports using a small test executable. The actual compiler and
model comparison run separately in the build above.

Without `--trusted-objects`, the replay rebuilds every dependency and
extension and calls `leanchecker` on each. A cache containing both
matching sources and independently trusted Lean objects may be supplied
with `--trusted-objects DIR`. The replay compares each dependency source
byte and rechecks every extension. The saved-report check only compares
bindings and proof logs. Run the commands above for fresh proof checks.

To run the concrete reset and branch tests separately, point `gmp` at
the directory containing `include` and `lib`. The optional
`--trusted-object` argument reuses a local compilation accompanied by
the identical `armv9.c`. Omit it to compile from source. The
[Makoto reader](branch_trials/src/main.mkt) constructs the binary input
and checks the observations from the independent probe. Supply `--old`
with the compressed baseline and its matching runtime to check the
earlier model.

```sh
"$py" -OB "$d/regenerated_run.py" --branch-probe --bundle "$bundle" --model "$c" \
  --runtime "$build/lib" --gmp "$gmp" --out "$work/probe-new.json"
```

Run the [callback fixture](regenerated_callbacks.sh) with both the
decompressed snapshot and the freshly generated translation unit. It
uses the same branch enum and byte observer headers as the native
runs. The fixture supplies synthetic register and byte inputs. A
separate reference encoder compares the opening bank, instruction
records and branch stream byte for byte.

```sh
CALLBACK_GMP="$gmp" sh "$d/callback_checks/test.sh"
sh "$d/regenerated_callbacks.sh" --model "$c" --gmp "$gmp" \
  --out "$work/callbacks-new.json"
sh "$d/regenerated_callbacks.sh" --model "$work/archived.c" \
  --gmp "$gmp" --out "$work/callbacks-old.json"
```

Each run covers 17,315 accesses over 130 steps, 24 fetch permutations,
the 96 descriptor bytes, every data length from zero through 64 in
both directions, all 98 register-delta sizes and 40 supported branch
samples. Six unsupported branch kinds and ten malformed event sequences
must fail at the intended check.

The recorded run rebuilt all 827 prerequisite modules in an empty
directory, checking 4,801 conclusions. It supplied that directory to
the extension replay, which checked 56 modules and 426 conclusions.
The two passes checked 883 modules and 5,227 named conclusions. The
observation digest is
`b416c483c5bf68ddc92130f0b8b872c1e3910c4ab6e10fb72a5a740f481e4096`.
The 18 replay tests and six staging controls passed.

## What the proof checks

The [Makoto token reader](branch_readback/README.md) extracts labels
from the generated branches and renders `BranchObservations.lean`.
The two Lean grammars check the token lists independently.

[The statement export](branch_programs/README.md) gives
[BranchProgram](BranchProgram.lean) a separate flattened program from
each source. For `BranchTo` and `BranchNotTaken` the programs contain
18 and 5 Sail statements, respectively, and 117 and 18 C statements. These counts describe
the complete input lists. Execution takes only one path at a time.
The target, address computed from it, conditional argument and exception
level are separate symbolic values. The interpreter checks the hint,
address, recording and sampling calls, branch announcement, PC write
and taken flag in order. It checks six taken kinds, including reset,
and the direct untaken path. [BranchInterpreter](BranchInterpreter.lean)
folds the resulting actions over the projected state and proves equality
of the two versions of the operand interpreter for every run length.

The [profile checks](branch-profile.md) include the two native probes.
[BranchProfile](BranchProfile.lean) executes the observed paths
through BRBEBranch and both SPEBranch forms. It checks 29 Sail and
116 generated C statements after excluding active recording and sampling paths.
[BranchProfileGuards](BranchProfileGuards.lean) resolves the decisions
using 43 Sail and 237 C instructions from the four profile queries and
the four register bit extractions. The common representations also
retain one unreachable stop per group, for 117 and 238 C instructions. Its EL0 result allows all 48 owner
and security combinations. Disabled paths still evaluate their guards.
The proof assumes a consistent register snapshot during each query.

[BranchReadback](BranchReadback.lean) checks both sets of Sail and C
tokens for the whole hint function and the reset continuation through
the exception check. It rejects the cross-revision pairing.
[BranchWrites](BranchWrites.lean) keeps a separate reset local and
models early termination if reset catch raises an exception.
[BranchArbitrary](BranchArbitrary.lean) works from any flat state.
Coverage is checked at the current PC against the current fetched bytes,
including after writes. The result stops at the first failed, unsupported
or out-of-range step. [BranchTransfer](BranchTransfer.lean) specializes
the result to the fixed retail entry, terminal PC, return kind, 96 output
bytes and preservation of surrounding memory.

The [address reader](translation_tables/src/flow.mkt) separately interprets the
AArch64_TranslateAddress wrapper. It enumerates four access classes,
both settings of profiling at entry and at exit, RME, the initial fault,
three possible debug outcomes and a granule denial. The [Lean
specification](AddressFlow.lean) checks ordered effects on every one
of these 384 inputs per table. Debug may throw before publication.
A successful exit writes the virtual address, announces translation end
and publishes the descriptor in that order in the newer model. The
proof transports the traces through an arbitrary shared state transformer
that may fail. Comparing across revisions requires the additional
regime, context and announcement actions to leave that state unchanged.
[EmulatorCallbacks](EmulatorCallbacks.lean) reads the target set,
two outcome definitions and the Sail and C wrapper tokens. It checks
that both notifications return unit without changing the state.

[The context reader](translation_tables/src/context.mkt) follows the
regime selector, S1 TLB context dispatch, all four context builders and
`AArch64_GetTranslationStartInfo`. It tracks the origins of the eight
descriptor fields and the VMID, ASID and CnP values. Unspecified fields
remain unspecified. [AddressContext](AddressContext.lean) checks the
32 selector and 80 context cases. The two matched projections agree
for any common model of read effects, including failure. The comparison
across revisions requires those added reads to succeed without changing
state. The [register refinement](ADDRESS-REGISTERS.md) reads 67 Sail and 169
C sections, including 20 getters, 14 caller sites and VMID selection.
It checks 19 runtime bodies, 11 header declarations, 93 managed cells
and 62 negative controls. It assumes consistent answers for
`CurrentSecurityState` and `ELUsingAArch32` at EL2 and EL3, common
unspecified choices and the documented storage and runtime semantics.

[BranchRecorder](BranchRecorder.lean) compares tokens of the complete
`observe_cut` procedure and both model enum declarations with a
restricted program. Its switch admits five of the eleven enumerators.
It computes the byte by shifting and combining all three flags. The
proof connects successful emission to the [wire inverse](BranchWire.lean)
and characterizes exactly the possible sequence of 20,069,980 records
in the matched projections. The failure return, missing sample, changes
to shift or tag and a truncated body are checked separately. The PC
comes from the paired bank or instruction packet. The theorem assumes
the observer runs on the specified snapshots and the reported I/O status
is correct. It does not establish actual callback placement, physical
register sampling or file-system semantics.

[CallbackRecorder](CallbackRecorder.lean) models each active
`step_byte` update and works backwards from a successful copy of the
initialized buffer cells. It derives the earlier observer's stream
predicate, including the shared direction byte and the order of repeated
accesses. [CallbackBank](CallbackBank.lean) proves that the 97-slot
register scan writes exactly the changed slots in order and updates
the previous bank. Its packet theorem needs a checked instruction
record, the successful callback run and byte-level copy assumptions.
It does not require a separate hypothesis about which slots changed or
the association between callback ordinals and buffer positions.

[CallbackMachine](CallbackMachine.lean) relates the machine's unsigned
descriptor and instruction address tests to the corresponding mathematical
ranges and proves the buffer capacity invariant. It derives the packet
result from successful machine updates, including the fetch mask.

The two data-only inputs `RetailBoot.lean` and `HiddenDispatchData.lean`
come from the original retail step qualification. The replay checks
both full digests before compiling. The active callback and bank models
are handwritten. The header digest detects changes. The proof assumes
that actual C execution follows these models, including addresses,
call placement, the values sampled, successful little-endian copies and
I/O. The controls exercise duplicate instruction fetches, repeated data
stores, read/write mixing, invalid descriptors and capacity limits.

## Limits

The projection and its control-flow, argument and temporary-slot readers
are trusted. The full semantics of Sail, C and the C compiler, all
arithmetic and allocation primitives, pointer lifetime and GMP internals
are outside these theorems. The model uses ordinary flat memory, the
selected AArch64 execution profile, disabled recording and sampling,
inactive guarded stack and a zero instantiation of the untaken branch
argument. The reset catch, physical address walk, debug and protection
helpers are summarized. No termination or valid-output theorem holds
here for arbitrary images or arbitrary initial inputs. Other first
open families are exception propagation outside the checked wrappers,
loader and host behavior, the completeness of the native observer and
whole-package refinement. The assurance stage is S0.
