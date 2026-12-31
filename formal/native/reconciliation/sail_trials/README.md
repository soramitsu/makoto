# Predicted instruction effects

This program decodes the measured code and predicts what each instruction
does before any emulator runs. It replaces Capstone and Z3 in
`vector_isa.py` for the Sail trials and the operand comparison.

* `operands PLAN` answers the plan of [vector_operands](../vector_operands)
  with the typed operands of every word.
* `program FAMILY TABLE` writes the program for
  [instruction_trials](../instruction_trials). Family 0 has one trial for
  each instruction, 1 has sixteen and 2 is the single BSL control.
* `effects FAMILY STATES TABLE` evaluates the same instructions on the
  states of `instruction_trials plan`.
* `rows WORDS` prints the terms of little-endian words, for comparison.

A table is `grouped CODE` for the batch and its fallback, `caller PLAN
IMAGE` for the linked caller with the plan of `vector_checks caller-plan`,
or `word NAME PC HEX`. The caller uses the rules of the runtime observer.

```sh
MAKOTO_DRIVER=PATH sh formal/native/reconciliation/sail_trials/test.sh
```

The rows, programs and effects in the test come from the Python observer.
The code is [synthetic](../vector_operands/fixtures/operands.s) and
includes all 68 supported Sail forms. The caller comes from
[vector_checks](../vector_checks/fixtures/README.md). The quotient of a
division is an input of its own, so that row differs from the Python form.

The decoder refuses some words that the Python observer accepted. None of
them occurs in the measured code:

* scalar `add` and `sub` on D registers, and `addp` to another width
* a move into a vector lane, and shifted `movi`
* a shift of the zero register, and `umaxv` of four words
