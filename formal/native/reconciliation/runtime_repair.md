# Separately pinned runtime candidate and fixed-width helper audit

The [bit primitive audit](semantics_ir.md#bit-operations-and-pointer-forwarding)
found that `update_fbits(1,0,0)` leaves the bit set. This packet turns the
pending patch into a build with its own identity and examines the other
fixed-width helpers in `lib/sail.c`. The candidate is not the qualified
runtime. The policy build, its reports and all recorded executions keep the
original helper.

| Artifact | SHA-256 |
| --- | --- |
| Model `armv9.c`, unchanged | `74b5d1e22aca1a8baaeadbc633f640eac2c1a6bba1ddf7afcf3a1a37fca46014` |
| Object `armv9.o`, unchanged | `b57f60bd865fd8bcedba88e2282fe183bb0b1cb9c56525123e33538e569a1ec1` |
| Original `lib/sail.c` | `6039a7dea71d6d06f95578187aa64555a515c1330c98d05a770eefe6370a331f` |
| Candidate `lib/sail.c` | `e06cd6c1dff1045ad8f76f38a5c2e97c2c78c97eb0480ac94b5c59ae61ed2b93` |
| Original executable | `6fffa741399b2e97a4923c4b6b41d4e0a7dc5ee54d7ec94c5a4d7ca81cbdcb65` |
| Candidate executable | `e875ae1fadcf872625f49a1b6c3cc97e9403fa967d3deeaa9ccb81d0bb3df985` |
| `update.patch` | `660253a0bc923b1a16e97f65f61334302ccbf0623e3259ccedbd5984e9c77f0b` |
| Report | `6e8ea8a2e252719466164373ad2c857844f819a6de0707c52a48876173468ab9` |

[The driver](runtime_repair.sh) compiles the complete model twice in separate
folders. Both objects equal the policy object and both executables are equal.
Linking the original runtime by the same procedure gives the original
executable. In the LLVM listings only `sail.c.ll` differs, and there only
`update_fbits` has a different body. The patch is three lines shorter, so
the line numbers in the assertions of `slice` and `slice_inc` also move by
three.

## Repeated on the candidate

| Evidence | Result |
| --- | --- |
| Runtime listing and runtime walk | Walk identical to the recorded one |
| Control-flow table and pointer forwarding | Byte-identical to the recorded tables |
| 512 fixed-width and 37,632 long-bitvector cases | 0 failures. The original fails 128 |
| Exception tag and payload trial | 128 pairs pass |
| Reset choices | 10 programs, two objects, recorded post-states |

These are finite executions. They do not prove the runtime correct.

## What depends on the runtime

The driver builds a graph with every symbol named in a function body of the
seven listings. No runtime function refers to `update_fbits`. 987 generated
functions call it and 9,537 of 41,861 can reach it, including `zstep_model`
and `z__InitSystem`.

The report keeps its issued driver names. [The source list](runtime_sources/drivers.json)
names the present C templates and readers in which each of these programs
names its entries. The entry `zstep_model` of five closure and concrete
programs has no such source. It is listed there under `issued` and is not
confirmed.

* In the generated listing `update_fbits` is only an external declaration, so
  its body cannot affect tables built from that listing. The flow and pointer
  tables are recomputed here with the candidate runtime listing and have the
  same bytes. The pending-exception, decoder, link and reached-call proofs
  were not rerun. The driver only checks that the text of their scripts names
  no runtime source, runtime listing or compiler.
* The exception trial has its own `main`. `update_fbits` is not among the
  symbols that program reaches. It was repeated anyway.
* These recorded executions reach the helper, refer to the original
  runtime and **were not repeated**.
  `qualification-integrated-20261222`: `trials`, `policy-trials`,
  `float-trials`, `memory`, `retail`.
  `qualification-closure-20261222`: `execution`, `storage`, `vector`, `atomic`.
  `qualification-concrete-20261222`: `ram`, `replay`, `supplement`, `scalar`,
  `vector`.
  Packets dated before 22 December use earlier builds and are outside this
  comparison.

All 4,293 generated calls pass a zero word, index zero and a bit that was
masked with one or read by a one-bit accessor. The theorem `updateSites`
shows that both bodies return the same word on such operands. This is an
argument for why the old observations should transfer, conditional on the
textual call-site check. It does not replace running them.

## Helper specifications

[RuntimeRepairFixed](RuntimeRepairFixed.lean) writes each C body as a Lean
function on 64-bit words. The result is `none` when the C expression is
undefined under C11, so a theorem that concludes `some r` also proves that
the shifts are defined. `Rep s v` says that a `sbits` record holds exactly
the vector `v`, with length at most 64 and zero unused bits. The theorems
quantify over all operands satisfying the stated precondition.

| Helper | Direct calls | Precondition | Result |
| --- | ---: | --- | --- |
| `safe_rshift` | 38,705 | None | Proved, `safeRshiftTotal` |
| `convert_fbits_of_sbits` | 5,448 | Canonical operand | Proved, `fbitsCorrect` |
| `convert_sbits_of_fbits` | 4,435 | Length ≤ 64. Canonical exactly when the word fits | Proved, `sbitsCorrect` |
| `update_fbits`, candidate | 4,293 | Index < 64 | Proved, `updateCorrect` |
| `update_fbits`, original | 4,293 | Wrong for clearing a set bit | Counterexample, `originalWrong` |
| `shl_mach_int` | 1,201 | Count 0 to 63, nonnegative, result < 2^63 | Proved, `shlMachCorrect` |
| `undefined_sbits` | 113 | Right only for width zero | Counterexample, `undefinedPositive` |
| `add_sbits`, `sub_sbits` | 101, 66 | Equal lengths, 1 to 64 | Proved, `addCorrect`, `subCorrect` |
| `shr_mach_int` | 87 | Count 0 to 63 | Proved for an arithmetic shift, `shrMachCorrect` |
| `append_ss`, `append_fs`, `append_sf` | 66, 60, 21 | Second length < 64, total ≤ 64 | Proved, `appendSSCorrect` and two more |
| `not_sbits` | 23 | Length 1 to 64 | Proved. Counterexample at length zero, `emptyNotWrong` |
| `xor_sbits`, `or_sbits`, `and_sbits` | 19, 11, 16 | Equal lengths | Proved, `bitwiseCorrect` |
| `eq_sbits`, `neq_sbits` | 17, 7 | Equal lengths, canonical | Proved, `eqCorrect` |
| `eq_bit` | 4 | Bits | Proved, `eqBitCorrect` |
| `bzhi_u64` | 0 direct | Length 1 to 64 | Proved. Undefined at zero, `zeroUndefined` |
| `convert_lbits_of_fbits` | 31,220 | Length ≤ 64 | Word given to GMP proved, `longWordCorrect` |
| `convert_lbits_of_sbits` | 5,531 | Length ≤ 64 | Same. 544 calls have no length bound |

Not covered are the other helpers that combine words with GMP values:
`convert_fbits_of_lbits`, `convert_sbits_of_lbits`, `append_64`,
`update_lbits`, `bitvector_access`, `sail_int_get_ui` and the conversions
between machine and GMP integers. Runtime helpers that the model does not
call are not examined.

## Defects outside the preconditions

[RuntimeRepairDefects](RuntimeRepairDefects.lean) gives the operands that
fail and [the linked test](runtime_repair_helpers.c) runs them.

* `not_sbits({0,0})` shifts a 64-bit word by 64, which is undefined. On this
  target it returns length zero with all 64 bits set, so the empty vector
  stops comparing equal to itself. `add_sbits` and `sub_sbits` make the same
  undefined shift with the right value.
* An append with a 64-bit second operand also shifts by 64. Its first operand
  must be empty, and the target value is then right.
* `undefined_sbits` always returns length zero. All 113 uses build the result
  that follows an exception label. Of the calls to those functions, 909 test
  the pending exception next and 5,428 call a function that has no path to
  the label.
* `eq_sbits` ignores the lengths. A conversion with a length above 64 clears
  the word.

No call in the model was found that reaches the first two. The proposed
replacement for the shifts is kept as `proposal.patch`. It is not in the
candidate. `proposedArithmetic` and `proposedAppend` prove its Lean form for
every length from 0 to 64, and `bzhiCompatible` and `shiftCompatible` show it
returns the old result wherever that was defined. `undefined_sbits` has no
width argument, so a correct width needs a change in the code generator.

## Call sites

[The site analysis](runtime_sites/README.md) bounds the lengths and counts
at the direct calls of the pure helpers from the generated C text. It ignores
branch conditions. Of the calls that carry a length or count precondition,
102 are not bounded that way. Each names the exact Sail guard that excludes
the bad operands, and [RuntimeRepairGuards](RuntimeRepairGuards.lean) proves
the arithmetic from guard to precondition. The closest case is A32 `CRC32`,
where a size of 64 would give a 96-bit append. Its body asserts
`size - 1 < 32` first.

[The probe](runtime_repair_probe.c) counts operands in an instrumented copy of
the candidate. One generated A64 word runs in each of 16,000 processes
forked after reset. One of them returned with a Sail exception still
pending. No helper call had operands outside its precondition or unused bits
set. `eq_sbits`, `neq_sbits`, `shr_mach_int` and `undefined_sbits`
were never called, so the probe says nothing about them.

## Trusted steps and open items

* Reading each C body as its Lean definition is trusted. The driver checks
  that the C quoted above each definition is the compiled text. A generated
  Lean table compares the definitions with 329 rows of compiled output, and
  the shift sanitizer reports the seven tested operands modelled as undefined
  and none of the 564,295 cases or table rows modelled as defined.
* The site analysis reads the C text, not a compiled form. Its simplifications
  are listed in its README.
  That each guard is evaluated before the call it protects, with the operand
  lengths used in the lemmas, is read from the Sail source.
* Canonical operands are a hypothesis of the theorems. They are proved to be
  preserved by each helper and were observed by the probe. No proof covers
  all generated words that enter `convert_sbits_of_fbits`.
* The 544 unbounded `convert_lbits_of_sbits` calls are listed in `sites.json`.
* Clang, the linker, GMP, the operating system and the hardware are trusted.

## Controls

Three wrong bodies at the patch position fail 128, 384 and 128 of the 512
cases and are also rejected by the source comparison. Four changed
specifications and five changed preconditions each fail inside the named
theorem. 20 false closed claims are refuted. Removing a Sail guard,
narrowing a shift bound, changing a call index and applying the patch twice
each fail with the expected message.

## Replay

`e` is the folder with the recorded packets. The portable check runs no
compiler and no archived object. Both commands build the Makoto readers with
`KAMOTSU`, or take them from the folder in `PROOF_READERS`. They need `jq`.

```sh
d=formal/native/reconciliation
sh "$d/runtime_repair.sh" --evidence "$e" \
  --archive target/services-02/runtime-repair-20261222
```

A fresh run needs Lean 4.30.0 with `leanchecker`, GMP and the qualified
Darwin ARM64 toolchain. `$lean` must also be on `PATH`.

```sh
sh "$d/runtime_repair.sh" --evidence "$e" \
  --gmp /opt/homebrew/opt/gmp --lean-bin "$lean" --out "$work/runtime-repair"
```
