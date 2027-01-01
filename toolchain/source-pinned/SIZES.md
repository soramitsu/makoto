# Linked width contracts

Run the following command with a standalone source kit and frozen tools.

~~~sh
PATH=/usr/bin:/bin sh toolchain/source-sizes-test.sh "$BIN/makoto-derive" "$BIN/makoto-package" "$KIT"
~~~

The root is `soranet_pq`. Its library closure includes the kit revisions
of `sha3` and `keccak`. The program has no constant loan, so its byte
slice bound remains 67,108,864 under rules 2. This regression uses
`makoto-source-model/8 archive-coverage-v176`. The ordered 535 pairs
of statement IDs and goal digests are independently pinned from the
reference release, with one space between fields and LF after each pair.

Method 212 (wire 312) checks a complete three-way selector and the
assignments used by a caller. Its first width is affine in an integer
selector from zero through two. The second width is twice the first
plus a positive trailer. The third comes from three literal cases.
The fourth is the trailer. The six numeric parameters must fit in
16 bits and the trailer must fit in the first width's base. The rule
checks the actual record declaration, all constructor values, each
relevant guarded assignment and the original claim. Only a complete
checked match on the option establishes the fields in a caller. A
guarded array read also requires the original loop guard, nonnegative
index and exact index equation. The checker accepts at most 96 premises
and 65,536 statement bytes.

Method 214 (wire 314) checks closed arguments or a closed postcondition
with a true antecedent. It reads every sequence length from method
213's checked nullary byte definitions. It limits the statement to
8,192 bytes and the argument conjunction depth to eight. The proof
establishes the exported contract. The independent executable tests
also exercise the implementations.

The negative pins change width 1184 to 1185 in the middle constructor
and change the used width in the positive example from 1568 to 1567.
Each negative run updates the base, goal and ordinary digests of the
original selections before checking the resulting evidence.

Method 213 (wire 313) checks fixed byte arrays with literal updates.
For a bounds obligation it reads the index, length and complete byte
domain from the original statement. For a closed refinement it follows
the exact nullary definitions through at most eight expansions to a
replicated byte. It checks at most 32 updates per expression and rejects
invalid indices, bytes and lengths. The [closed array test](../source-nullary-test.sh)
checks different valid indices and an out-of-bounds update.

The renderer tracks a shared borrow of a byte array constant when the
argument resolves in the checked body. Within these supported profiles,
such a borrow anywhere in the linked package selects the wide slice
bound for the whole package. The model 7 profile requires that borrow.
The model 8 profile rejects it. Both permit the slice view operator.
