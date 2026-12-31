# Edwards arithmetic comparison

[The script](compare.sh) checks the SHA-256 pins of the complete Edwards
source and its interface. It compiles a copy of the module, its seven tests
and [accessors](access.mkt) for the private field functions with
[the comparison](compare.mkt). The function bodies are unchanged. The
expected answers come from [another implementation](reference.mkt) with
eight 32-bit digits and projective points.

## What the full library proves

The [wide 0.2 consumer](../check.sh) replays 983 of 987 obligations.
All six operations have contracts and paired examples. Five of the nine
original test assertions replay. Four remain open, covering point addition
and order, decompression of the basepoint, compression of the identity
and basepoint, and the combined field encoding and zero inversion test.

The field contracts follow each carry across ten alternating 26-bit and
25-bit limbs. They specify the two carry folds by 19, the final masked
subtraction, the subtraction bias of 256 times the modulus and the
ten-term convolution for each product limb. The convolution model uses
the same wrapping word operations as the executable code.

For **p = 2²⁵⁵ − 19**, the two assertions in `field_boundaries` now
establish six exact results. Normalizing p + 18 gives 18, adding one to
p − 1 gives zero, and subtracting one from zero gives p − 1. Squaring
p − 1 gives one, the square of the stored square root of −1 gives
p − 1, and adding the curve constant to itself gives its stored double.
These results concern specific inputs. General field multiplication
correctness modulo p remains open.

The other three proved assertions check the low 255 bits of the encoded
modulus, rejection of that coordinate, both sides of the strict scalar
bound, reduction of the largest 512-bit input and multiplication of the
group order by itself plus two.

The scalar contracts describe a recurrence over all 512 bits. Each
step doubles a residue, appends a bit, subtracts the order in eight
32-bit limbs and uses the last borrow to select the next residue.
Multiply-add computes 64 base-256 digits before reduction. Each
coefficient includes at most 32 byte products, one addend byte and
a carry no larger than 8,191. The sum fits in 21 bits.

The fixed-base product scans the two halves of the scalar together.
Each of 128 rounds doubles the accumulator, selects a point by masks
and adds it. The four choices are the identity, the basepoint, its
multiple by 2^128, and their sum. The encoding contract requires the
low 255 bits to be below 2^255 − 19. The final reduction preserves
canonical encodings. A successful `verify_equation` requires a scalar
below the order. Keys accepted by `is_prime_order_key` have a canonical
y. Montgomery output has its high bit clear.
These properties leave the group law, the scalar multiplication equation
and general signature correctness open.

The [integer model](../Scalar.lean) proves the borrow recurrence and
modular result for any list of bits. For any three 32-byte inputs,
`multiply_add` shows that the 64 columns of byte products and carries
leave zero final carry and reduce to `(a * b + c) % order`. The model
also checks the scalar order in radix 2^32, the column and product
bounds and preservation of the sign bit in the final encoding fold.
It assumes that the implementation uses the modeled packing, shifts,
masks and coefficient indices. The native checker independently verifies
the Makoto contracts.

The [17 source edits](controls.tsv) include changing the low limb of the
subtraction bias, replacing the convolution factor 19 with 18 and
reversing each original field assertion. Other edits change coordinate
and scalar bounds, encoding, shifts, borrow propagation, word selection,
a multiplicand, the final fold and two test vectors. Every edit must
retain the original item's ordered obligation IDs and reopen exactly
the expected goals with K0201.

## What the runtime tests check

All seven original tests run first, with their nine assertions evaluated.
These runtime checks do not qualify a library release or establish
constant-time machine code.

## Running the comparison

Point `PACKAGE` at the trial export of `curve25519_dalek` and `BIN` at the
Makoto tools. From this directory run

```sh
sh compare.sh "$PACKAGE"
```

The default build [leaves out](../../plain.awk) the contracts and loop
invariants of the scratch copy, as a release does. With `CHECKED=1` it
evaluates them all, which takes much longer. `SANITIZE=1` adds the address and
undefined behavior sanitizers.

## What is compared

Each run combines 148 upstream vectors, 43 scalar and encoding boundary
rows, and 64 deterministic SHA-512 samples. [The cases](cases.mkt) have the
SHA-256 of the input that the earlier Python tool wrote. For all 255 rows the
reference checks every output byte of four operations with exact integers,
projective Edwards arithmetic and a Montgomery ladder. Six more results per row cover
normalization of one wide and two narrow field inputs, addition,
subtraction and multiplication of the canonical operands. Field vectors
include full u64 lanes, full u32 lanes, the modulus boundary, a second
carry out of bit 255 and each lane in isolation.

An additional 102 encodings exercise the last canonical value, all
19 values at or above the modulus and a cleared bit in each of bytes
1 through 31. Both sign bits are tested in every case. The reference reduces
the coordinate independently and compares all 32 output bytes.

The comparison checks the 100 upstream known answers for prime-order key
admission and the verification equation. The reference also decides both
predicates on **all 255 rows**. An earlier run compared the same 255 rows with
Rust Dalek 5.0.0. The program rejects twelve independent
changes to a known-answer row, one per predicate and one high byte in each
of the ten 32-byte outputs.
