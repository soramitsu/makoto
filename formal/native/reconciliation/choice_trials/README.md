# Positive memory-operation sizes

Run `sh formal/native/reconciliation/choice_trials/test.sh` from the
repository root with Kamotsu, jq, gzip and shasum on PATH. Supply a built
`choice_trials` executable as the optional argument to replay that binary.
The test checks the four [loop fixtures](../mops_loops/fixtures), both
variants of each instruction, two inner tag loops, forty call labels,
a synthetic two-edit patch and the bytes of a complete synthetic driver.
Its 33 rejection cases cover malformed bindings, helper bodies, jumps,
assertions, alignment, source and library premises, and event streams.

The executable accepts these subcommands. File arguments carry JSON
unless identified as C or binary. Failed checks return nonzero without
writing a partial result.

* `bind INDEX PROGRAM` returns the loop bindings for CPY, CPYF, SET or
  SETG (indices 0 through 3). `calls PROGRAMS` lists the helper calls in
  each named program. Traversal stops at a matching node so that arguments
  of a call do not contribute additional calls.
* `sites choices.json INPUT` joins the four parameter lists to all
  decoder labels and retains the original site ordinals.
  `alignment choices.json BODIES` checks the ordered generated-C chain.
  `premises choices.json SOURCES` also checks the Sail stubs, copy width
  and runtime division path. The reader authenticates the plan bytes.
* `patch choices.json SPANS MODEL` consumes two byte ranges and the
  original C model. Its first line contains the candidate SHA-256 and
  renamed definitions. The remaining bytes are the unified patch.
* `loops INDEX BODY Run.c.in` wraps the two generated C loops for one
  target. `driver choices.json BODIES MODEL Prelude.c.in Observer.c.in Run.c.in Main.c.in`
  assembles the observer from the two definitions, four target bodies,
  generated C declarations and templates.
* `trials` emits a JSON summary line and 900 seven-word little-endian
  requests. `verify OBSERVED` independently computes and compares every
  four-word event in the supplied binary. The answer stream stays in the
  checker. The observer receives only requests.

The [packet host](../integrated_build.py) selects this computation with
`--run-mops`. It authenticates inputs, runs Clang and the Lean checks,
and seals or compares the nine files described in the [replay guide](../effect-mops.md).
The original report digest remains mandatory.

## Fixture provenance

`observed.bin.gz` contains 43,758 events from a fresh Clang/GMP run
of the extracted generated loops linked to a reconstructed Armv9.4
object (C source SHA-256
`24bc355cd812478dd075b63e437a715087d75a0ee6017ee8ddd1b771afcd84e1`).
The private comparison reconciled temporary identifiers for matching
and restored the object's own names for linking. A separate comparison
of source and generated programs restored four inlined option tests to
helper calls in the projection inputs. Those changes are confined to
qualification fixtures. Both the previous oracle and this reader agree
with the C event stream. Its SHA-256 after decompression is
`5b2e6758c2a732f4582983050d720754e02e4fe1a4e6d7c8fd1b49eeb6941c31`.

Full publication against the production model and report pins remains
open. Both readers rejected publication of the reconstructed packet.
