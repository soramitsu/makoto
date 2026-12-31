# P-code of the grouped words

`grouped_pcode` adds the operations of the grouped batch and its scalar
fallback to [pcode_effects](../pcode_effects): `INT_DIV`, `INT_XOR`,
`INT_LESS`, the byte reductions `NEON_uaddlv` and `NEON_umaxv`, the two
scratch vectors `TMPQ1` and `TMPQ2`, and one forward branch inside a word.
It refuses loads, stores and transfers. Those words stay with
`pcode_effects::compare`.

* `bank` binds the registers from the first 78 rows of `translate`.
* `special` tells whether a row needs this package.
* `compare` compares one row with the [effects](../grouped_effects) of the
  same word. It asks Z3 and returns the formula of every difference.
* `corrected` does the same for a vector write whose p-code keeps the
  upper half of its register. It first requires that only those bits differ.
* `graph` writes a formula for `symbolic_circuit expression vector`. The
  terms have no division, so the quotient is a free constant until here.
  The graph gives it the operator `bvudiv` with its two operands.

[grouped_isa](../grouped_isa) is the program and holds the regression.
