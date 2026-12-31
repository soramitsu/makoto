# Evaluating helper replies

The [Makoto checker](src/main.mkt) runs the Sail and generated C helper
bodies separately. It follows branches, explicit jumps, memory writes to
result pointers and handled exceptions. The two programs must agree on
the projected replies. For a constrained choice the C result must be
the checked default, and every source choice is tested separately.

The [configuration](programs.json) names the helper definitions, request
tags and the eight primitive mutations. The host uses the shared
[Makoto parser](../helper_syntax/src/main.mkt) on the adapted definitions.
The checker rejects collisions with its reserved adapter names.

* `prepare` converts the tuple and register spellings used by these
  definitions into the shared grammar.
* `banks` evaluates 128 shift pairs, five constrained requests, four
  rounding modes, 18 FP constants and 768 VFP expansions. Register
  values use [partial words](../../../../std/partial_bits.mkt) with explicit
  widths. A numeric result that needs an unresolved bit is rejected.
* `masks` checks 32,768 inputs against an independent arithmetic result.
  It distinguishes 23,360 returned pairs, 1,216 undefined exits and
  8,192 failed assertions. The ordered transcript records the low
  rotation bits and accounts for all assignments of the high bits.
* `mutations` and `probe` require success on the original programs and
  failure after each specified edit.

## Immediate expansion and A32 shifts

The [helper reader](../helper_syntax/src/main.mkt) preserves nested Sail
blocks in `:helper-s` mode. The A32 effect reader uses `:flat-s` for
instruction positions and the enable audit uses `:enable-s` to retain
throws and syndrome writes. C declarations use the generated function
name as the parser key. The C reader resolves labels before evaluation.

* `immediates` compares 24 enum choices and 163 expansion rows, both
  interpretations of each input byte, and all four FPCR modes for
  128 implementation choices. Every A64 feature mask runs in both
  execution states. The reserved C exit must reach its dummy return.
* `carry` produces 128 paired immediate and carry patterns. The
  [trial renderer](../operand_trials/README.md) instantiates the seven
  low input bits for each pattern.
* `shifts` checks the wrapper and flag-setting helper separately on
  both sides. The bit origins identify 32 input bits and carry. All
  1,025 returned wirings and 255 RRX assertion cases must agree.
* `immediate-edits` makes the 26 [Sail and C edits](immediate_edits.json)
  used in the [helper replay](../execution-helpers.md). Each edit must
  change the first occurrence of its named fragment. The host reruns
  the paired evaluator for each changed program.

The [wire fixture](wires.jq) supplies small synthetic programs.
The source and C programs have separate environments. Wire operations
use [symbolic bits](../../../../std/symbolic_bits.mkt), and a branch
that needs the value of a symbolic bit is rejected. Run
`sh formal/native/reconciliation/helper_syntax/test.sh` and
`sh formal/native/reconciliation/reply_tables/test.sh` from the repository root.

## SVE pattern counts

The [pattern configuration](counts.json) names eight interpreted Sail
definitions and 12 source templates. `count-source` locates all 20 bodies
by name, checks the templates and verifies the policy for bits above
the active vector length. `count-prepare` normalizes the Sail power
expression and the generated label prefix before parsing.

In `counts` mode the two interpreters evaluate all 32 patterns for each
of five vector lengths and four element sizes. The generated scans and
power-of-two loop are limited to 20,000 steps per call. The selector
table drives a flag check for every distinct count. Saturation checks
ask which side of each signed or unsigned bound an arbitrary input lies
on and verify the returned low bits and saturation flag. Vector tests
use [symbolic bit origins](../../../../std/symbolic_bits.mkt) to check
1,860 lane placements and each register access, including the upper bits
of partially written registers.

The [small fixture](counts.jq) has two distinct counts per element size
and length. It checks 40 predicate cases. The [full packet](../inner-effects.md)
checks 214 cases and mutates nine helpers.

Run the synthetic paired programs and rejection checks from the repository
root with a matching compiler and package manager on PATH.

```sh
sh formal/native/reconciliation/reply_tables/test.sh
```

The [reply rows](../reply_rows/README.md) bind those results to the
argument traces. See [the proof boundary](../execution-replies.md) for
the full packet commands and remaining assumptions.

## Scalar registers and saturation

The [scalar inputs](scalars.json) name the seven abstract helpers,
eight register definitions, and six additional generated C definitions.
The [scalar host](../integrated_proof.py) authenticates and hashes the
original bodies with `--run-scalars`. It uses the separate [addition reader](../a32_reader)
to bind the 32-bit addition and NZCV equations.

* `scalar-source NAMES BASE` binds every Sail helper to one declaration.
  `register-source NAMES BASE MODEL` also checks the two mode constants
  in both languages, all three physical register dispatches, the overloads
  and the first User arm of the Sail bank selector.
* `scalar-prepare` translates source update expressions into calls for
  the shared helper parser. The interpreter reads the implicit width
  of `Zeros()` from the current frame. It follows generated C labels
  and the physical reads and writes to `zR0` through `zR30`.
* `scalar-helpers` and `scalar-bank` each take a pair containing a
  compiled-language flag and one parsed program. Each program must
  pass independently before the host compares its records with those
  of the other language. The helper mode checks 528 paths in 176 width
  cases and 192 abstract X-register routes. The physical mode checks
  312 routes, including high-half preservation for A32 writes and
  zero-register behavior for A64.

The fixture hashes come from the previous interpreter. On a local C
projection, both hosts rejected an unconditional slice at width zero.
A disposable copy restored the Sail guard for a positive comparison.
The resulting 28,100-byte helper report and the 65,408-byte bank report
from the unmodified projection matched their previous bytes. All nine
host controls passed after a local temporary was renamed to match
the issued control. A separate differential run covered 18 accepted
inputs and 144 refusals. This comparison does not replay the pinned
[executable packet](../concrete_scalar.md).

The Makoto reader also rejected seven changed User register mappings
that the previous interpreter accepted. It matches numeric Sail labels
8 through 14 as integers. Comparing their strings to integer indices
previously selected the identity fallback. The portable test changes
the R13 mapping to R14 and checks the failing read.

The earlier mask, bank and SVE count reports remained byte-identical.
A frozen release closed 6,288 obligations. Independent verification and
a locked rebuild reproduced the executable, Ofuda and evidence.
All 1,198 native examples and tests agreed with the interpreter.
