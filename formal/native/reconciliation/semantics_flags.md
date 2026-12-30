# The flag and PAN decoders from their LLVM text

Five of the 3,909 decoders reach the instruction bodies of CFINV, AXFLAG,
XAFLAG and SETPAN. SETPAN has two encodings. This extension proves the
complete call of each of the five, from the LLVM entry to the LLVM return, for
every instruction word, register state, heap and placement. The bodies were
proved [earlier](semantics_bodies.md). New here are the feature tests, the
test of the IT block, the Sail exceptions and the GMP calls below them.

| Decoder | Position | Feature | Exceptions |
| --- | ---: | --- | --- |
| `decode_cfinv` | 2949 | `FEAT_FlagM` (108) | UNDEFINED |
| `decode_axflag` | 2912 | `FEAT_FlagM2` (131) | UNDEFINED |
| `decode_xaflag` | 3901 | `FEAT_FlagM2` (131) | UNDEFINED |
| `decode_aarch32_instrs_SETPAN_A1enc_A_txt` | 2135 | `FEAT_PAN` (51) | UNDEFINED |
| `decode_aarch32_instrs_SETPAN_T1enc_A_txt` | 2136 | `FEAT_PAN` (51) | UNPREDICTABLE in an IT block, then UNDEFINED |

## The statement

[SemanticsFlagDecoder](SemanticsFlagDecoder.lean) contains the result.
`follows` says that the byte run of the compiled decoder does what the pinned
Sail path `InnerEntry.run` decides.

* When the path calls the body, the run returns zero, the registers have the
  values of the Sail clause and no exception is pending that was not pending
  before.
* When the path throws, the run returns zero with `have_exception` set. The
  exception record has the number of that exception and its unit payload. The
  throw location is a new heap string with the source span of the `throw`.
  The strings of an earlier exception are freed. The registers are unchanged.
* The only other stops are a refused stack slot, a refused heap object and a
  failed allocation inside GMP. None occurs when the environment has room.

In both cases every other byte of a live region keeps its value and no heap
object is lost. `duty` states the same as a phase of the
[threaded refinement](semantics_threaded.md), for any representation of the
remaining state. `again` shows that the state after a throw meets the memory
premises of the next call.

`operands` ties the PAN bit to the pinned operand table: bit 9 of the A32 word
and bit 3 of the T32 halfword.

## The IT block

The pinned path asks its environment for the result of `InITBlock` and takes
any answer. The compiled function computes it, and `UsingAArch32` asserts
AArch32 state when the feature vector has no AArch64 level. The path has no
such assertion. `follows` therefore has a premise for this decoder alone:
`InITBlock` has a result and the environment gives that result.

The premise is not hidden. `asserts` proves that the compiled decoder stops
the process when the assertion fails. `path_never_stops` proves that the path
does not. `fetched` proves that the assertion holds after every T32 fetch of a
16-bit instruction, by the earlier decode proof. `block_sail` identifies the
result with the definition that the operand proofs use.

## The memory model

[SemanticsFlagMachine](SemanticsFlagMachine.lean) extends the instruction set
of `SemanticsMachine` with stored pointers, slots larger than a word,
structure copies, void calls and calls to library functions. An instruction of
the old set runs through the old step function. One interpreter runs over two
memories.

* The byte memory has numeric addresses. The environment chooses every stack
  slot and every heap address. An access needs a live object, initialized
  bytes and the stated alignment.
* The block memory has named blocks with typed fields. A GMP integer is one
  field there and its value is an `Int`.

[SemanticsFlagSimulation](SemanticsFlagSimulation.lean) proves `simulation`:
for every program, a run on blocks that returns or aborts has the same result
on bytes, or the environment refused memory. The decoder runs are then
evaluated on blocks by the kernel, for all values at once, and carried back.
[SemanticsFlagQuick](SemanticsFlagQuick.lean) defines faster forms of the block
memory and of the search for a label for that evaluation. It proves them equal
to the forms above, so no statement of the result mentions them. It also
compares two results in an encoding where the first difference ends the
comparison.

## GMP

`Mpz` in [SemanticsFlagMemory](SemanticsFlagMemory.lean) relates 16 bytes and
the limbs that they point to with an `Int`. The structure holds a 32-bit
capacity, a signed 32-bit limb count and the limb address. The value is the
little-endian number in the limbs with the sign of the count, and the top limb
is not zero.

`Lawful` states what `__gmpz_set_ui`, `__gmpz_set_si` and `__gmpz_get_ui` do
to those bytes. It is a definition and a premise, not an axiom. The values are
the definitions `setUi`, `setSi` and `getUi` of
[RuntimeMixedModel](RuntimeMixedModel.lean). A setter may move the limbs and
may fail to allocate if some integer has no limb of its own. Bytes outside the
structure and outside the storage of GMP stay the same.

[SemanticsFlagInstance](SemanticsFlagInstance.lean) defines a GMP with one
limb and proves that it is lawful. `premises` gives a layout, a heap and
strings for every machine state whose scratch integer fits one limb.
`instances` in the decoder module satisfies every premise of `follows` and
`duty` together.

## What the decoders reach

The first four decoders reach 19 functions each, counting themselves. SETPAN
T1 reaches 28. The report lists them by decoder.

| Functions | Reached by | Earlier result |
| --- | --- | --- |
| The decoder, `IsFeatureImplemented`, `num_of_Feature`, `not`, the read of the feature vector and one of `HaveFlagManipulateExt`, `HaveFlagFormatExt`, `HavePANExt` | all | none |
| The instruction body | all | [body proofs](semantics_bodies.md) |
| `create`, `copy` and `kill` for `zexception`, `Error_Undefined` | all | none |
| `create`, `copy` and `kill` for `sail_string`, `sail_malloc`, `sail_free` | all | none |
| `convert_sail_int_of_mach_int`, `sail_int_get_ui` | all | C transcriptions in [RuntimeMixedModel](RuntimeMixedModel.lean) |
| `recreate_sail_int` | all | its GMP call only |
| `InITBlock`, `CurrentInstrSet`, `UsingAArch32`, `HaveAArch64`, `eq_InstrSet`, `undefined_InstrSet`, `Error_Unpredictable` | SETPAN T1 | none |
| `safe_rshift`, `sail_assert` | SETPAN T1 | used by the SEVL decoders |

Below them are nine library functions: `malloc`, `free`, `realloc`, `strlen`,
`__strcpy_chk`, `llvm.objectsize`, `__gmpz_set_ui`, `__gmpz_set_si` and
`__gmpz_get_ui`. `sail_assert` also calls `fprintf` and `exit` on failure. The
reader accepts that path only in its exact form and treats it as a stop.

## Checks

The [driver](semantics_flags.py) starts from the pinned LLVM listings, the C
model, the Sail sources and the reports of the earlier proofs.

* Each of the five Sail decode clauses, the feature tests, `InITBlock` and the
  functions below them must occur in the Sail sources in the text that the
  proof assumes. The C structures, the enumeration numbers and the register
  cells must match the compiled layout.
* The 37 functions are extracted from the listings and lowered. Eleven changed
  lines must be refused by the reader.
* Every module below the statement is built again with warnings as errors and
  checked with `leanchecker`. The 77 earlier modules must give their recorded
  output. Every theorem of the nine audited modules prints its axioms. Only
  `propext`, `Classical.choice` and `Quot.sound` occur.
* Seventeen changed definitions or statements and ten changed compiled
  functions must each break the proof at a named theorem. The same shortened
  modules without a change must be accepted.
* A C program calls the compiled decoders with the real GMP and allocator on
  668 states. The Lean interpreter runs the same program data, on bytes for 38
  of the states and on blocks for the others. All results agree. This is a test
  of the reader and of the memory model, not a part of the proof.

A recorded run contains the program data, the output of every module and a copy
of the body report. `--archive` compares all of it with the present sources.

## Trusted parts

* The Lean kernel and the [LLVM reader](semantics_images/README.md), which turns
  the text into the program data. It rejects every line outside its grammar.
* The meaning that `SemanticsFlagMachine` and `SemanticsFlagMemory` give to
  LLVM instructions and to `malloc`, `free`, `realloc`, `strlen`,
  `__strcpy_chk` and `llvm.objectsize`.
* `Lawful` for the linked GMP
* `Linked` for the static linker and the model start: the objects lie apart,
  below 2^64, and the constants have their text.
* The clang front end that produced the text, and everything after it

## Open premises

* `Boots`: the start of the generated model stores the feature vector that
  `InnerObserve.query` computes.
* `Shows`: the state before the call has initialized objects with these
  pointers. `again` keeps the heap strings across a throw.
* `Passes` for SETPAN: the dispatcher hands over the PAN bit. The other three
  decoders ignore their operand.
* `Answers` for SETPAN T1, as explained above

## The other decoders

Eight decoders reach only library functions that this model or the
[earlier one](SemanticsMachine.lean) defines: the three of SEVL and these
five. The driver counts what more library functions would add. Each row adds
its functions to those above.

| Added contracts | Functions | Decoders |
| --- | ---: | ---: |
| none | 0 | 8 |
| `__gmpz_add`, `and`, `clrbit`, `cmp`, `get_si`, `mul_2exp`, `set`, `setbit`, `sub`, `sub_ui`, `tstbit`, `llvm.memcpy`, `llvm.memset`, `llvm.abs.i32`, `__assert_rtn` | 15 | 69 |
| `__gmpz_cdiv_q`, `clear`, `combit`, `fdiv_q`, `fdiv_q_2exp`, `init`, `init_set_ui`, `mod`, `mul`, `neg`, `pow_ui`, `tdiv_q`, `__strcat_chk`, `printf`, `strcmp` | 15 | 1,524 |
| Emulator memory, further integer and text output functions | 15 | 2,945 |
| `__gmpz_xor` | 1 | 3,047 |
| Rational numbers | 16 | 3,810 |
| `__gmpz_abs` | 1 | 3,860 |
| `__gmpz_set_str` | 1 | 3,883 |
| `__gmpq_abs` | 1 | 3,891 |
| Parts of rational numbers, `__gmpz_sqrt` | 5 | 3,909 |

A row counts decoders whose library calls would all have a meaning. Their
functions also need the reader to accept more instructions, and loops need
invariants. The best single function is `llvm.memcpy`, which completes one
decoder.

## Reproduction

```sh
e=target/services-02
d=formal/native/reconciliation
python3.12 -OBS "$d/semantics_flags.py" \
  --semantics "$e/qualification-semantics-20261222" \
  --integrated "$e/qualification-integrated-20261222" \
  --packet "$e/qualification-sail-20261221" \
  --arm "$e/qualification-dispatch-20261221/arm64" \
  --model "$e/armv9-policy-20261222/armv9.c" \
  --sail "$e/qualification-sail-20261221/inputs/new/arm-v9.4-a/src" \
  --bodies /path/to/body/report --runtime /path/to/runtime/report \
  --gmp /opt/homebrew/opt/gmp --lean "$(lean --print-prefix)" \
  --out /path/to/new/folder
```

`--archive FOLDER` in place of `--bodies`, `--gmp`, `--lean` and `--out` checks
a recorded run without Lean or a compiler.

The [Makoto reader](semantics_records/README.md) checks the active driver
hashes before accepting either the issued or current identities in a
stored report. Fresh reports use the current identities.
