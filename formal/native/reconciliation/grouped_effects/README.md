# Effects of the grouped code

`grouped_effects` decodes the words of the grouped batch and its scalar
fallback and gives their register changes and memory accesses as
[bit-vector terms](../solver_terms). It adds the rules that the shared
[A64 effects](../instruction_effects) do not have: the remaining
conditions, `sbcs`, `msub`, `udiv`, `tbz`, lane moves and the two vector
families of the batch. Both replace the class `Effects` of
`vector_isa.py`.

`solver_terms` has no division. The quotient of `udiv` is therefore a free
constant named `quotient`, and the caller must give it its value.
`division` gives the two operands. `trial_records` computes the quotient
from them when it evaluates an instruction.

`trial_records` writes the records of
[instruction_trials](../instruction_trials/README.md#protocol):

* `describe` gives the program entry of one instruction.
* `extent` gives the size of its input state.
* `concrete` evaluates the accesses and the changed registers for one
  state. It refuses a memory access outside the data page.

The rules are written by hand. They do not come from Sail, SLEIGH or an
emulator. [sail_trials](../sail_trials) holds the regression.
