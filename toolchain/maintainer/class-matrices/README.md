# Replaying arithmetic class evidence

Run from the repository root.

```sh
sh toolchain/classes-test.sh target/toolchain/makoto-seed
sh toolchain/derive-test.sh target/toolchain/makoto-derive
```

The fixtures preserve exact Ukehi statements and original
`makoto-linear/4` certificates from the compiler release with Ofuda pin
`3304fe149f59de37abbad6d9ad4de8fb78b378c3eb5de9dc956022b1f89af31f`.
The files have no trailing line feed. The test verifies each identity
and a digest of every signed cell reconstructed from source. Matrix
digests cover the decimal column count followed by each row-major
cell's sign, low and high unsigned limbs, comma separated, then a line
feed. A single sign bit of one means negative.

* `symbols::type_code_in#s454.postcondition.4` exceeds the column limit
  before splitting. Its first arm closes by propagation and uses the
  single row `[-1]`. The second has 103 rows and 110 columns. The test
  mutates each of the 103 weights, checks the first branch and ordering,
  and refuses malformed receipts.
* `number::number_half#s50.invariant_preserved.1` has 57 rows and 33
  columns after integer difference closure. The test also exercises
  unsigned 64-bit endpoints and a false source claim.
* The derive test regenerates a smaller sum example from a disposable
  package, including its statement and every outer digest. A changed
  coefficient and a false bound each fail after rebinding the digests.

## Scope

`replay-classes` extends `replay-frames` with `makoto-class-matrices/1`.
It requires an unprepared `arithmetic_classes` selector. The statement
comes from the pinned source inventory. The class rule collects the
claim as false and each hypothesis as true. It interns full terms,
propagates equality and forced Boolean values, and treats opaque terms
conservatively. Up to 64 integer vertices including zero can use
difference closure. A path from x to y of cost c implies y ≤ x + c.
Opposite paths of cost zero establish equality. This optional closure
uses a shared budget of one million cubic steps.

The column order follows the minimum originating identifier of each
integer class. A counterexample assigns each column its class value.
The same valuation therefore satisfies the emitted addition,
subtraction, scalar multiplication and comparison rows. Omitting
disequalities or other premises strengthens the refutation obligation.
When the column count exceeds 112 variables, the supported split tests
both truth values of the last undecided gate input. Propagation must
exclude the true arm and the false arm must yield a complete matrix.

The implementation limits the class graph to 4,096 nodes, 320,000
propagation visits, 128 rows per emitted matrix and 113 columns
including the constant. Unsupported statements and other wire shapes
receive no replay count. For each supported matrix, the unchanged
embedded arithmetic kernel checks the full ordered weight vector,
including zeros. A bad weight or malformed certificate fails replay.
These checks neither certify the executable nor establish correctness
of the native backend.
