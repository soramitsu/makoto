# Recorded executions and mixed helpers on the repaired runtime

[The repair packet](runtime_repair.md) left three gaps: the recorded executions
that reach `update_fbits` had not been repeated, the helpers that combine
machine words with GMP values had no proof, and one probe word returned with a
Sail exception pending. This packet examines all three on the same candidate.
The candidate is still not the qualified runtime.

| Artifact | SHA-256 |
| --- | --- |
| Original `lib/sail.c` | `6039a7dea71d6d06f95578187aa64555a515c1330c98d05a770eefe6370a331f` |
| Candidate `lib/sail.c` | `e06cd6c1dff1045ad8f76f38a5c2e97c2c78c97eb0480ac94b5c59ae61ed2b93` |
| Report | `1229e55602d89e65fa6b1415572ae47468f51fe450e0c28700374c41ae06cb66` |

## Recorded executions

[The replay](runtime_replay.sh) uses each packet's own driver, inputs and
expected output and changes only `sail.c` in the link. The original runtime
must first reproduce the recorded executable. Three links follow: the
candidate, a copy that counts calls of `update_fbits`, and a wrong body that
returns its operand. If the output accepts that one, a second wrong body
inverts the bit.

A wrong body counts as detected only if a result shows it: a difference from
the record, an error status of the program or a refused link. A signal, the
time limit, a failed copy and a missing tool stop the driver.
A reader that ends with status 0 and prints nothing also stops the
driver, as in [answer_host.sh](answer_host.sh).
In `integrated/retail` the wrong body may not end by itself. After a signal
or a limit, its cut streams count only if they contain a byte that differs
from the recorded stream at the same place.
[The test](runtime_controls_test.sh) covers these cases.

Every comparison covers the complete raw output. `memory`, `storage`,
`replay`, `supplement` and `scalar` are compared with recorded files. `trials`
and `policy-trials` are compared with the stream that their own driver
generates, whose digest is the recorded one. `float-trials`, both `vector`
sets and `retail` are compared with recorded digests, one for each program or
output file. `execution` and `atomic` use a digest for the register bank and
files for the rest. No set had lost its record, so the original runtime never
had to supply one.

| Set | Programs | Cases | Inputs | Calls | Processes | Sensitive |
| --- | --- | ---: | --- | ---: | ---: | --- |
| `integrated/trials` | a32 | 78,156 | `678980aa58c4` | 139,815 | 1 | Yes |
| `integrated/trials` | count | 89,664 | `7cc761fcedca` | 450,504 | 1 | Yes |
| `integrated/trials` | lp64 | 615 | `225662fca031` | 0 | 1 | No |
| `integrated/trials` | predicate | 7,483 | `784e41a5cf53` | 972,831 | 1 | Yes |
| `integrated/trials` | remaining | 4,821 | `36b856cbeaf0` | 151,265 | 1 | Yes |
| `integrated/trials` | search | 5,121 | `b9cbdd9c6a4b` | 580,760 | 1 | Yes |
| `integrated/trials` | vector | 27,821 | `347ccc875247` | 786,417 | 1 | Yes |
| `integrated/policy-trials` | a32 | 78,212 | `678980aa58c4` | 139,815 | 1 | Yes |
| `integrated/policy-trials` | count | 89,664 | `7cc761fcedca` | 450,504 | 1 | Yes |
| `integrated/policy-trials` | lp64 | 615 | `225662fca031` | 0 | 1 | No |
| `integrated/policy-trials` | policy | 79 | `e3b0c44298fc` | 0 | 1 | No |
| `integrated/policy-trials` | predicate | 7,483 | `784e41a5cf53` | 972,831 | 1 | Yes |
| `integrated/policy-trials` | remaining | 4,821 | `36b856cbeaf0` | 151,265 | 1 | Yes |
| `integrated/policy-trials` | search | 5,121 | `b9cbdd9c6a4b` | 580,760 | 1 | Yes |
| `integrated/policy-trials` | vector | 27,821 | `347ccc875247` | 786,417 | 1 | Yes |
| `integrated/float-trials` | both objects | 6,381 (2,789,767 instructions) | `e827823e1d34` | 46,784,760 | 12,762 | Yes |
| `integrated/memory` | both objects | 3,648 (15,776 instructions) | `3faa1dd8dc68` | 708,032 | 10,368 | Yes |
| `integrated/retail` | constraint-policy | 1 (20,069,979 instructions) | `eeeacff2fd1b` | 701,917,267 | 1 | Yes |
| `integrated/retail` | integrated | 1 (20,069,979 instructions) | `eeeacff2fd1b` | 701,917,267 | 1 | Yes |
| `closure/execution` | policy object | 5,146 | `edf65bbce625` | 143,384 | 2 | Yes |
| `closure/storage` | RAM and tag probe | 6,240 | `a95f89da7cfc` | 0 | 1 | No |
| `closure/vector` | both objects | 1,174 (155,132 instructions) | `c2338f69f199` | 2,395,932 | 2,348 | Yes |
| `closure/atomic` | policy object | 528 | `041d4e6d0290` | 1,056 | 2 | No |
| `concrete/replay` | policy object | 8,360 | `3edc355fa03e` | 359,226 | 4 | Yes |
| `concrete/supplement` | policy object | 1,932 | `b75989d882be` | 18,820 | 2 | Yes |
| `concrete/scalar` | policy object | 24,384 | `6bcf73cba5c7` | 44,769 | 1 | Yes |
| `concrete/vector` | both objects | 7,825 (2,530,890 instructions) | `38ed03372ace` | 43,932,428 | 15,650 | Yes |

Cases are counted as in the original report. Calls are summed over every
process of the counting run, including both builds and helper programs where a
set has them.

Every comparison is equal. No call cleared a set bit, had a nonzero operand or
index, or a bit above one, so the two bodies agreed on every observed call.
The last column says whether a wrong body changed the output of the set.
"No" means that its equality is no evidence about `update_fbits`. The `lp64`,
`policy` and `storage` programs never call it. Each `atomic` program calls it
once, in `AArch64_GetVARange` with a zero bit, and records nothing that depends
on the result: a body that inverts the answer also passes.

Equal output carries the recorded comparison with Sail over to the candidate
for these inputs. These are finite executions.

Not repeated:

* The Sail interpreter runs. They need the Sail compiler.
* `concrete/ram`, `integrated/runner` and the Lean parts of
  `closure/storage` and `concrete/scalar`. They execute a Lean model over
  recorded streams, not C.
* `hardware.bin` in `concrete/vector`, an observation of an Apple processor
  that does not involve the runtime.
* The derivation of the retail schedule, which needs `capstone`, `z3` and
  Unicorn. The pinned instruction stream was used.
* Packets dated before 22 December. They use earlier builds.

## Mixed word and GMP helpers

[RuntimeMixedModel](RuntimeMixedModel.lean) models an `mpz_t` as a memory cell
holding an unbounded `Int` and an `lbits` as a length and a cell address, so a
result can share the cell of an operand. `Holds h d v` says that descriptor
`d` holds exactly the vector `v`: the length is its width and the cell its
unsigned value. The theorems in [RuntimeMixedProof](RuntimeMixedProof.lean)
and [RuntimeMixedMore](RuntimeMixedMore.lean) hold for every width below 2^64 and every operand that satisfies the
precondition. Each also states that no cell changes except the result and,
where used, the static `sail_lib_tmp1`.

| Helper | Calls | Precondition besides `Holds` |
| --- | ---: | --- |
| `convert_sail_int_of_mach_int` | 131,585 | None |
| `convert_mach_int_of_sail_int` | 38,487 | Value fits a signed 64-bit word |
| `convert_lbits_of_fbits`, `convert_lbits_of_sbits` | 31,220, 5,531 | Length ≤ 64 |
| `sail_unsigned`, `sail_signed`, `length_lbits` | 16,376, 993, 761 | None |
| `convert_fbits_of_lbits`, `convert_sbits_of_lbits` | 9,057, 6,182 | Width ≤ 64. Above that, the low 64 bits |
| `vector_update_subrange_lbits` | 4,615 | `m ≤ n < width`, part has `n-m+1` bits, part not in the result cell |
| `append_64` | 1,872 | Result is the first operand, total < 2^64 |
| `UNDEFINED(lbits)` | 2,230 | Length from 0 to 2^64-1. The result is zero |
| `vector_subrange_lbits` | 1,164 | `m ≤ n < width` |
| `copy_lbits` | 916 | None |
| `add_bits_int`, `sub_bits_int` | 893, 89 | None, any integer |
| `append` | 732 | Total < 2^64, second operand not in the result cell |
| `zero_extend`, `sign_extend` | 597, 219 | New length from the width to 2^64-1 |
| `update_lbits` | 504 | Index < width, bit is 0 or 1 |
| `set_slice` | 378 | Part inside the vector and not in the result cell |
| `bitvector_access` | 170 | Index < width |
| `sail_int_get_ui` | 81 | Value from 0 to 2^64-1 |
| `shiftl`, `shiftr` | 74, 26 | Amount from 0 to 2^64-1 |
| `replicate_bits` | 92 | Fewer than 2^31 copies, total < 2^64, operand not in the result cell |
| `eq_bits`, `neq_bits` | 67, 9 | Equal widths |
| `slice` | 50 | Range inside the vector, operand not in the result cell |
| `xor_bits`, `and_bits`, `or_bits`, `not_bits` | 34, 31, 13, 22 | Equal widths |
| `add_bits`, `sub_bits` | 9, 5 | Equal widths |
| `arith_shiftr` | 8 | Amount from 0 to 2^64-1, operand not in the result cell |
| `get_slice_int`, `set_slice_int` | 2, 1 | Bits below position 2^64, any integer |
| `zeros`, `sail_truncate` | 4, 2 | Length from 0 to 2^64-1, or up to the width |

Calls are counted in the pinned listing of the generated model.

The model calls many of these helpers in place. The theorems allow the result
to share a cell with any operand unless the table says otherwise.
[RuntimeMixedGuards](RuntimeMixedGuards.lean) restates the in-place uses. It
and RuntimeMixedMore show what goes wrong outside the preconditions:

* `append` over its second operand, `slice` over its operand, and `set_slice`
  or `vector_update_subrange_lbits` over the inserted part destroy a value
  before reading it. So does `replicate_bits` over its operand.
* `arith_shiftr` over its operand tests the sign bit after shifting it away.
  `1000` shifted by one gives `0100`, not `1100`.
* `replicate_bits` counts with a signed `int`, so 2^31 copies overflow it.
* `append_64` takes the length from the result descriptor, not the operand.
* `CREATE_OF(mach_int, sail_int)` uses `mpz_get_ui` and turns -1 into 1.
  `CONVERT_OF` is right. The model does not call the first.
* `sail_int_get_ui` drops the sign and high bits, so a shift by 2^64 leaves
  the vector unchanged and a left shift by -1 shifts by one.
* `update_lbits` accepts an index outside the vector and stores a value that
  does not fit the length. It treats every nonzero bit operand as one, while
  `update_fbits` reads the lowest bit.

A lexical scan of the generated C follows each parameter to its callers. None
of the 7,748 calls of the eight aliasing-sensitive helpers shares an excluded
cell. The scan is a script, not a proof about C pointers.

No defect that the model reaches was found. Whether every reachable operand
satisfies its precondition is not proved. [The probe](runtime_mixed_probe.c)
checks it in 16,000 forked one-instruction programs: no call fell outside a
precondition. `sail_truncate`, `neq_bits` and `set_slice_int` were never called
there.

These are all the runtime helpers on bitvectors that the model calls, except
creation, destruction and printing. Not covered: arithmetic and comparison of
GMP integers, reals, strings, and the static vector functions in the generated
file.

## Trusted steps

* 19 GMP functions are assumed to behave as the definitions in the "GMP"
  section of the model, taken from the GMP manual. `report.json` lists them.
  They are definitions, not Lean axioms. LP64 and successful allocation are
  assumed too.
* Reading the quoted C as the Lean definitions. The driver checks that the
  quotations are the compiled text. [The linked test](runtime_mixed.c) runs
  80,000 valid cases on both runtimes against
  [a separate oracle](runtime_mixed/README.md), and 659 rows, 179 of them outside the
  theorems or with negative values, replay through the Lean definitions.
* Clang, the linker, the operating system and the hardware.

## The pending exception

Probe word 9,546 is `0xd52fff73`, `SYSL X19, #7, C15, C15, #3`, in the
encoding space reserved for implementation defined system instructions.

1. `AArch64_UnallocatedSysRegAccess` throws `Error_ImplementationDefined("")`
   for `op0` 01 or 11 with `CRn` 11 or 15 (`sysregs.sail:934`).
2. `__DecodeExecute` (`fetch.sail:261`) and `__TopLevel` (`fetch.sail:376`)
   pass on exceptions that they do not handle.
3. `step_model` has no handler. Only `main` in `elfmain.sail` catches this
   exception, and prints "Unsupported implementation defined behaviour".

Both runtimes do the same, also with all registers zero, so the seed and
`update_fbits` play no part. Of 256 neighbouring `SYS` and `SYSL` words,
exactly the 32 with `CRn` 11 or 15 return with this exception. The emulator
prints the message and stops.

This is correct Sail behaviour that `zstep_model` leaves to its caller. A
caller must test `have_exception` after every step: `__CycleEnd` was skipped
and the program counter did not advance. The emulator exits with status 0, so
its exit status does not show the condition.

The [Makoto reader](runtime_evidence/src/main.mkt) extracts the exception
tags and register bank, instruments the assignment to `throw_location`,
and checks the quoted Sail handlers. The [launcher](runtime_evidence/run.sh)
links each runtime three times against the same checked model object.
The reader checks each transcript against the expected word, exception
path, message and 32 neighbors as well as comparing the two runtimes.
A successful emulator exit alone would miss a changed message.

## Controls

* A wrong `update_fbits` body changes the output of every set marked yes above.
* Seven wrong runtime bodies are each noticed by exactly the expected helpers.
* 32 edits, 12 to definitions, 10 to results and 10 to preconditions, each
  fail inside the intended theorem. 16 false closed claims are refuted.
* The alias scan reports an edited direct call and an edited call whose shared
  cell is visible only through a parameter.
* A changed quotation and an unlisted GMP function are refused.

## Replay

`e` holds the recorded packets. Use a Kamotsu built from this checkout.
Archive replay recomputes the cases, expected values, Lean table and
source scans. It checks the pending transcript without running Sail,
Clang or Lean. The [reader table](runtime_evidence/readers.json) keeps
the six source identities at revision `7013f4fc5` separate from the
current checked files. The C probe retains its original comment to
preserve its issued bytes. The packet checks the table digest and
the reader checks every current file before returning the issued map.

```sh
d=formal/native/reconciliation
sh "$d/runtime_evidence/test.sh"
sh "$d/runtime_options_test.sh"
sh "$d/runtime_replay_packet.sh" --evidence "$e" \
  --archive target/services-02/runtime-replay-20261222
```

A fresh run repeats the recorded executions first. `integrated/retail` alone
takes over an hour. Use Lean 4.30.0 with `leanchecker`. The sets under
`integrated` and both `vector` sets are in [runtime_joint.sh](runtime_joint.sh).
They use the functions of the drivers that made the records.

```sh
sh "$d/runtime_replay.sh" --evidence "$e" --gmp /opt/homebrew/opt/gmp \
  --out "$work/runs" --set integrated/trials   # and each other set
sh "$d/runtime_replay_packet.sh" --evidence "$e" --gmp /opt/homebrew/opt/gmp \
  --lean-bin "$lean" --runs "$work/runs" --out "$work/runtime-replay"
```
