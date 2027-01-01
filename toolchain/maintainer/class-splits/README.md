# Replaying split arithmetic classes

Run both checks from the repository root.

```sh
sh toolchain/splits-test.sh target/toolchain/makoto-seed
sh toolchain/derive-test.sh target/toolchain/makoto-derive
```

These original Ukehi statements and `makoto-linear/4` certificates
come from the package driver with Ofuda pin
`f7aeb78b3fd99c33553b4293f18fb927df1cceb1186eda3787313b0ec66ee5ef`.
The fixture files have no trailing newline.

| Fixture | Obligation | Leaves | Signed cells |
| --- | --- | ---: | ---: |
| lex | `lex::skip#s7.termination.1` | 19 | 8,304 |
| number | `number::number_read#s72.invariant_preserved.1` | 15 | 38,541 |
| load | `resolver::resolver_load#s113.overflow.1` | 7 | 6,076 |
| decimal | `files::put_decimal#s32.postcondition.1` | 3 | 754 |

The first test checks each file digest, the statement identity and a
digest covering all 53,675 signed cells. The plan encodes each matrix
with one byte each for row and column counts. Each row-major cell has
a one-byte negative flag and an unsigned 128-bit little-endian
magnitude. This internal format is produced entirely from the statement.
The test removes an active coefficient in every branch, reverses and
extends the leaf sequence, and checks a rescaling. The second test
rebuilds a small package, changing both branch order and the source
bound. Every mutation rebinds the outer digests.

## Scope

`replay-splits` retains `replay-classes` and adds
`makoto-class-splits/1` for unprepared `arithmetic_classes` receipts.
It reconstructs the complete ordered plan before checking any
coefficient. A bounded difference analysis decides when to keep the
current matrix and when to split a pending propositional gate. For
example, bounds on a−x and b−y bound (a+b)−(x+y). This pass only
selects the frontier. Every matrix there still requires its own
contradiction under the original arithmetic kernel. Both truth values
of each selected gate are checked in order, true before false.

Equality propagation, integer columns and rows follow the
[arithmetic class rule](../class-matrices/README.md). This extension
also interns literal elements and range endpoints, uses checked
two-limb literal products, and includes Euclidean division and
remainder bounds for positive constant divisors. For x = d·q + r
and d > 0, both x−d·q and r lie between 0 and d−1. When both
expressions occur on equal operands the matrix includes both
directions of the identity.

The frontier uses at most six rounds of sum bounds per matrix and a
shared work limit of 32 million. Traversal is bounded by depth six,
32 leaves and 8 MiB of plan data. Each matrix has at most 128 rows
and 113 columns including the constant. Unsupported syntax, incomplete
plans and exceeded bounds earn no split replay count. Malformed
evidence or a mismatched matrix on a recognized plan fails the
command. Prepared envelopes stay outside the extension.

## Two class components

`replay-class-components` extends `replay-range-frames` with
`makoto-class-components/1`. It accepts an unprepared `components`
receipt selecting `arithmetic_classes` for each of two scalar
comparisons joined by conjunction. No other pair of selectors is
eligible. Earlier modes report these envelopes as decoded only.

The statement determines both components. Preparation evaluates
literal list lengths and substitutes earlier positive definitions in
source order. Each side starts with the same simplified hypotheses,
fresh equivalence classes and its own bounded split traversal.
The checker concatenates the complete left plan and the complete
right plan before reading the weights. Together they must fit the
32-leaf and 8 MiB plan limits. Missing or reordered branches and
extra weights on a recognized plan fail the command.

The following fixtures come from the package driver with Ofuda pin
`f16c52e26bd1a055d3c461e5699c713dd10c78172036d82b8d3a4958e47b8ebd`.

| Fixture | Obligation | Leaves | Signed cells |
| --- | --- | ---: | ---: |
| lemma | `compiler::lemma_body#s8.termination.1` | 9 | 51,219 |
| catalog | `catalog::verify_catalog#s26.termination.1` | 8 | 13,149 |

The same test commands check both original statements and receipts,
the digest of all matrix cells, both selectors, mutations in every
branch and a source change that falsifies just the right comparison.
