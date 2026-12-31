# Replaying focused arithmetic evidence

Run `sh toolchain/focused-data-test.sh target/toolchain/makoto-seed` in the repository root. The two files in this directory preserve the canonical Ukehi statement and exact certificate for `lex::number_end#s38.invariant_preserved.1`. The compiler Ofuda pin is `8422f20537977768505a1d5b00a6dc2fcfa13248d9312f8a5d7eeae5f1fbff0f`. Neither file ends in a line feed.

The Makoto probe checks the goal identity and both ordered production matrices. The first has 31 rows and the second has 32. Each has 29 signed columns, including zero columns. The regression checks all 1,827 cells and perturbs the 63 coefficients one at a time. Other controls cover a guarded equality, false conclusions, noncanonical wire data, changed identities, row counts and branch order. Small synthetic statements exercise Euclidean remainder, list update, default reads and integer conditionals. These statement mutations intentionally test the inner checker separately from the source and goal identity checks.

## Profile scope

`makoto-derive replay-focused OFUDA PIN ARTIFACT EVIDENCE_DIR PACKAGE` includes the checks made by `replay-abstract`. The additional interpretation is named `makoto-focused-data/1`. It uses the original unprepared `makoto-linear/4` focused wire format. It is selected explicitly by this command. The existing countdown rules have priority.

The verifier independently regenerates the authenticated source obligations and establishes each statement. For the focused subset it selects complete premises, opens leading implications and substitutes small definitions from earlier positive premises. It instantiates recognized element ranges with both guards intact. Each fresh integer can be assigned its actual value in a counterexample. For division by a positive literal, the quotient has both defining inequalities. For a read, equal indices of the same list imply equal results. An update affects a read only at the same in-range index. A conditional keeps both branches under their guards.

The checker lowers the resulting goal in declaration order and expands the complete counterexample tree. Only graphs with multiple branches or multiple rows enter the new rule. The statement determines this shape before any coefficients are used. The unchanged arithmetic kernel checks every selected branch. Missing, extra or invalid weights on such a graph fail replay.

The parser and graph expansion have fixed resource bounds. Unsupported statements and exhausted projections contribute no new replay count. An unsupported whole premise may be omitted, which strengthens the required conclusion. The rule cannot omit the conclusion. The command explicitly reports envelopes that only decoded. This additional check does not independently verify the native code generator.
