# Five instruction bodies and three decoders from their LLVM text

[SemanticsBodies](SemanticsBodies.lean) proves total correctness for five
execution functions in the pinned `armv9.ll`. Each theorem starts from an
arbitrary register state, heap, link address and stack placement.

| Target | Registers written | Sail clause |
| --- | --- | --- |
| `aarch64_instrs_integer_flags_cfinv` | C | `C = ~C` |
| `aarch64_instrs_integer_flags_axflag` | N, Z, C, V | `AXFLAG` |
| `aarch64_instrs_integer_flags_xaflag` | N, Z, C, V | `XAFLAG` |
| `aarch32_instrs_SETPAN_Op_A_txt` | PAN | `PAN = value` |
| `aarch32_instrs_SEVL_Op_A_txt` | event register | local event |

They are the complete set of execution functions whose reachable code uses
only scalars, their own stack slots and named registers. They are reached
from 8 of the 3,909 inner decoders. The other 2,568 targets need contracts
for GMP, allocation, strings, struct copies or barriers.

## What is proved

[SemanticsMachine](SemanticsMachine.lean) gives an operational semantics to
the LLVM instructions that `-O0` emits for this fragment. One interpreter
runs over two memories. `cells` holds typed objects. `bytes` holds single
bytes in live regions, checks bounds and alignment and places each stack
object at a computed address. `simulation` says that every successful cell
run has a byte run with the same result, unless the stack has no room.

[semantics_images](semantics_images/README.md) reads the functions from the
IR and refuses any line outside its grammar. The digests of the whole IR file
and of the two runtime listings it uses are fixed.

The final theorems `cfinv`, `axflag`, `xaflag`, `setpan` and `sevl` state
that the byte run ends with

* return value 0
* the registers of the Sail clause
* no change to any other byte outside the run's own stack, including the
  pending exception flag

`returns` removes the resource case when 256 aligned stack bytes are free.
`sample_state` gives a heap satisfying the premises for each register state.

[SemanticsBodyDuty](SemanticsBodyDuty.lean) restates the results as the body
obligation of the [threaded refinement](semantics_threaded.md). The heap of
one call is the entry heap of the next one.

## Three complete decoders

The SEVL decoders A1, T1 and T2 are proved from their LLVM entry to their
return. Their code reaches eight more functions: the AArch32 condition test,
its flag helpers and the assertion.

[SemanticsCondition](SemanticsCondition.lean) evaluates the compiled
condition test for all 256 combinations of the four flags and the condition
field. The other registers and the caller's stack stay symbolic.
[SemanticsDecoder](SemanticsDecoder.lean) combines this with the rest of each
decoder. `follows` compares the byte run with `InnerEntry.run`, the pinned
Sail path of the same decoder. It covers every instruction word, register
state, heap, link address and stack placement.

| Sail decision | Compiled result |
| --- | --- |
| The condition holds | The event register is set, nothing else changes, return 0 |
| The condition fails | No live byte changes, return 0 |
| The condition holds and A1 has condition field 15 | The process stops in `sail_assert` |

The premise `agrees` says that the environment of the Sail path holds the
flags stored in the heap. `duty` gives the same result as one phase of the
[threaded refinement](semantics_threaded.md) when 640 aligned stack bytes are
free. `instances` shows that the premises can be met for every register state
and instruction word.

The third row differs from an exception. Sail stops on a failed assertion,
and the generated C calls `exit(1)`. The A32 table selects A1 only for
condition fields other than 15.

These proofs start at the decoder function. The dispatch from a fetched word
to this call, the CPU loop and the operand passed by the caller are separate
obligations. `Passes` states the operand that the proof assumes.

## What remains trusted

* The LLVM reader and this account of LLVM. LLVM's own optimizer and ARM64
  backend come after the text examined here.
* The transcription of five Sail clauses into Lean. The driver compares the
  Sail source text of each clause and decoder with a fixed copy.
* The failing branch of `sail_assert`. The reader requires its exact text,
  which prints a message and calls `exit(1)`, and treats it as a stop.
* The C struct layout and register encoding, which the driver compares with
  the generated declarations.

The driver also runs the compiled native code and the Lean interpreter on
2,344 states and requires equal results. The decoder cases contain every flag
and condition value. In the 144 cases that stop, the native message must name
the source span of the Sail assertion. This is a test.

`DMB` also reaches no runtime function. Its generated C returns without any
effect because `sail_barrier` has an empty implementation. A theorem that
its body changes nothing would hide the missing barrier event, so it is
listed as open.

## Reproduction

```sh
e=target/services-02
python3.12 -OBS formal/native/reconciliation/semantics_bodies.py \
  --semantics "$e/qualification-semantics-20261222" \
  --model "$e/armv9-policy-20261222/armv9.c" \
  --sail "$e/qualification-sail-20261221/inputs/new/arm-v9.4-a/src" \
  --lean "$(lean --print-prefix)" --out /path/to/new/folder
```

The driver builds its Makoto readers with `KAMOTSU`, which has to come from
this checkout. Replace `--lean` and `--out` by `--archive FOLDER` to check a
recorded run without Lean. The driver rejects 10 malformed inputs, 9 changed bodies and 9
changed statements, each at a named place. The decoder modules are compiled
by [semantics_threaded.py](semantics_threaded.py), because they use the
earlier 293-module closure.
