# AdvSIMD and scalar floating point from reset

[The trial](vector_replay/README.md) links the same observer as the
[scalar conversion trial](integrated-float-trials.md) against each
complete generated object. Both include the two runtime repairs. The
second also includes the [provisional constraint policy](constraint_guards/README.md).
Each program runs in a new process from `model_init` and `z__InitSystem`.
Only the program words are loaded directly. MOVZ, MOVK, FMOV and MSR
establish the inputs through `zstep_model`.

[The packed register reader](vector_elements/src/elements.mkt) checks the two
generated element helpers and the runtime subrange operations used by
the three conversion loops. It also checks the loops and the helpers
are identical in both models.

## Replay

Run from the repository root with a Kamotsu built from this checkout.
The [trial generator](simd_trials/src/main.mkt) emits the setup instructions,
exception states, all 111 words of each snapshot and the observer sources.
The [host](integrated_float_trials.py) supplies the authenticated selector
table and captured registers to the [extension reader](vector_extra/README.md).
That reader checks hardware admission and generates the additional
requests for instructions missing on the reference CPU. The
[standalone test](simd_trials/test.sh) checks four initial frames,
96 legal conversion forms, 12 reserved encodings, both trap paths
and the first and last pages of each binary16 sweep without a Sail build.

```sh
d=formal/native/reconciliation
export KAMOTSU="$PWD/target/makoto/bin/kamotsu"
sh "$d/simd_trials/test.sh"
sh "$d/vector_extra/test.sh"
sh "$d/vector_selectors/test.sh"
sh "$d/vector_elements/test.sh"
sh "$d/vector_replay/test.sh"
q=target/services-02
packet="$q/qualification-sail-20261221"
arm="$q/qualification-dispatch-20261221/arm64"
root="$q/qualification-concrete-20261222"
python3.12 -OBS "$d/integrated_float_trials.py" --run-vectors --packet "$packet" --arm "$arm" \
  --archive "$root/vector"
python3.12 -OBS "$d/integrated_float_trials.py" --run-vectors --packet "$packet" --arm "$arm" \
  --vector "$root/vector" --archive "$root/vector-bits"
python3.12 -OBS "$d/integrated_float_trials.py" --run-vectors --packet "$packet" --arm "$arm" \
  --vector "$root/vector" --bits "$root/vector-bits" --archive "$root/vector-decode"
```

Replay authenticates the stored hardware results and proof logs. It
regenerates the program bytes, expected trace digests, source bindings
and Lean modules. It checks the inventory and contents of each packet.
It runs the Makoto readers without executing the archived observers
or rerunning Lean. The [conversion plans](vector_elements/README.md)
use `--vector` to check packed registers and `--vector` with `--bits`
to check the inner decoders. The standalone test compares both plans
against compact synthetic inputs.

For fresh qualification, set `leanbin` to the Lean 4.30.0 `bin`
directory. Use the qualified Apple ARM64 processor, compiler, GMP and
object trees. The hardware observer's instruction support, results
and executable digest must match the original run. A different
processor can implement additional optional instructions.

```sh
work=$(mktemp -d)
python3.12 -OBS "$d/integrated_float_trials.py" --run-vectors --packet "$packet" --arm "$arm" \
  --build "$q/armv9-integrated-20261222" \
  --policy-build "$q/armv9-policy-20261222" --gmp /opt/homebrew/opt/gmp \
  --lean-bin "$leanbin" --out "$work/vector"
python3.12 -OBS "$d/integrated_float_trials.py" --run-vectors --packet "$packet" --arm "$arm" \
  --vector "$work/vector" --lean-bin "$leanbin" --out "$work/vector-bits"
python3.12 -OBS "$d/integrated_float_trials.py" --run-vectors --packet "$packet" --arm "$arm" \
  --vector "$work/vector" --bits "$work/vector-bits" \
  --lean-bin "$leanbin" --out "$work/vector-decode"
```

| Packet | SHA-256 of `report.json` |
| --- | --- |
| `vector` | `db3ff2e7677878822d6232c110ac02334bb62774314a990b1aaf9bbaa703627c` |
| `vector-bits` | `d926cbae0d5422b72b75d0e975f9d7ec18aaec71797b143f6f3334d493dcadf6` |
| `vector-decode` | `2d17b7698fe522b5f2256e1105b0b68d5315b1ebf924a6069e6890f18a0fb533` |

## Native coverage

[Selection](vector_selectors/src/selection.mkt) compares the Sail and generated
C A64 routes and ordered `A64_DataProcFPSIMD` clauses. It authenticates
the call records against the earlier execution formals. The inventory
contains 160 vector targets and 14 scalar floating-point targets. The
scalar `float_convert_int` target has a separate trial.

| Per build | Count |
| --- | ---: |
| Programs | 7,825 |
| Instructions including setup | 2,530,890 |
| Reset and step observations | 2,538,715 |
| Candidate words | 3,420 |
| Accepted words | 2,341 |
| Undefined instruction trials | 1,079 |
| CPTR_EL3 access trap trials | 558 |
| Reached execution targets | 174 |
| Reached decoder tags | 558 of 561 |
| Associated static calls | 565 of 568 |
| Associated argument positions | 3,858 of 3,869 |

Initial SEE is zero. The mask of tag 83 covers tags 84, 85 and 406
and its decoder has no `Error_See` exit. This accounts for the three
unreached calls and their eleven positions. Conversely, the zero-immh
retry from tag 339 reaches tag 405. The trial checks the resulting SEE
and all eight width and index arms of vector insert. Static call counts
follow the decoded tag and selected arm. There is no instrumentation
inside the object.

[The hardware observer](simd_trials/observer.c.in) executes each candidate
on four input frames. It records SIGILL or the resulting X0–X3, V0–V3,
NZCV, FPCR and FPSR. It exercises 2,275 accepted words directly. For
the other 66 accepted words the host lacks the needed extensions.
[Separate arithmetic references](vector_extra/src/arithmetic.mkt) cover the
21 I8MM, 19 SM3 and two SM4 cases on all four frames. They cover the
24 BF16 cases on three frames chosen for exact finite results. The
remaining 1,079 words fault on the host and must deliver the undefined
instruction exception in the models. One valid word per reached tag
is also repeated with FP access disabled. The trap checks include
the saved syndrome, PC and status at EL3.

## Conversion loops

[The lane evaluator](simd_trials/src/lanes.mkt) uses
[integer arithmetic](../../../std/binary_conversion.mkt) to convert each
signed or unsigned lane and combine the FPSR flags. The first family has
32 decoder call sites. The two adjacent families add 16.

| Handler suffix | Call sites | Legal forms | Invalid forms |
| --- | ---: | ---: | ---: |
| `fp16_conv_float_bulk_sisd` | 32 | 64 | 8 |
| `fp16_conv_float_tieaway_sisd` | 8 | 16 | 2 |
| `fp16_conv_int_sisd` | 8 | 16 | 2 |

These shared handlers also implement the 32-bit and 64-bit forms.
All 96 legal forms are checked against the hardware frames and also
run on the models with NEP set under all four FPCR rounding modes
for three additional input frames each.

Every 16-bit pattern occurs in each of the 12 conversion operations at
each of three lane counts, giving 2,359,296 lane conversions per build.
The counts are one scalar, four packed and eight packed elements. The
ten floating-point to integer operations cover both signs of destination
and five rounding modes. The other two convert signed or unsigned
integers to binary16 using the reset rounding mode. The sweep clears
FPSR before each instruction. Packed inputs group consecutive patterns,
so the sweep covers individual values and samples lane combinations.

## Proof and evidence boundaries

[The reader](vector_selectors/src/bind.mkt) matches the three entire Sail
and C conversion bodies, tracking operand, loop, result and branch
roles. [The loop proof](ConcreteVector.lean) relates the inclusive
signed loop to an ordered Sail traversal. It handles arbitrary state
changes and failure inside the common element operation. It establishes
the active and inactive lane rules under the stated return assumptions
and proves the three priority mask implications.

[The packed proof](ConcreteVectorBits.lean) calculates the unsigned
64-bit slice length including offset zero, relates shift and narrowing
to extraction, and verifies the ascending per-bit set or clear loop.
It lifts this result through every conversion iteration, including
source truncation and scalar destination merging. Its final theorem
for normal returns determines all 128 output bits. The generated
`ConcreteVectorForms` module checks the size, count, direction, sign
and rounding fields of all 96 selectors and specializes the packed
theorem.

[The decoder reader](vector_elements/src/decoders.mkt) matches all 48 complete
inner decoder bodies and 328 argument positions. It checks the enabled
FP16 reply, all four rounding branches, seven runtime operations, field
order, mask cardinalities and the generated error exits. For each
decoder on both builds it also requires rejection of changes to the
unsigned predicate, source register and propagation of exceptions.
[The decoder proof](ConcreteVectorDecode.lean) establishes the same
admission and arguments for arbitrary five-bit source and destination
fields, including register aliases. The generated `ConcreteVectorWords`
module checks the 108 high-bit patterns. With 1,024 register pairs
each, these cover 98,304 admissible and 12,288 undefined instruction
words at the inner decoder interface. The `throughLoop` theorem
composes accepted calls with the packed traversal for an arbitrary
initial register file.

Fresh runs use Lean and `leanchecker` on 38 distinct declarations.
The three packets audit 11, 27 and 35 declarations respectively,
sharing the traversal and packed proofs. Lean must reject ten false
claims in the first packet and eight each in the other two.

The combined proof starts at the inner decoder and assumes successful
access checks before entering the loop. It assumes a common
conversion primitive, faithful register and scratch storage, and the
specified GMP arithmetic and bit operations. The readers and the
mapping from matched syntax to these definitions are trusted. This
leaves general C semantics, conversion helper equivalence, arbitrary
feature and register states, and exceptional control outside these
loops open. The larger 174-target census provides concrete comparisons
on the selected inputs.

`targets.json` lists generated C symbols. `bindings.json` and
`selectors.json` identify the decoders, body hashes and candidate
words. `hardware.bin` contains the four sets of 16-word records, each
beginning with the fault flag. `programs.bin` stores a 32-bit instruction
count followed by the words of each program. `traces.json` gives the
suite, byte offset, byte length and digest of all reset and step
observations per program. The [111-word observer](integrated-float-trials.md)
includes both register files, exception registers and control state.
The native runs require byte-for-byte equality before hashing.
