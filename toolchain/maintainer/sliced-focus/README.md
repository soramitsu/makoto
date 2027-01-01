# A sliced receipt with 51 weights

The raw files `statement` and `certificate` preserve the exact statement and
evidence for `expr::type_expression#s648.postcondition.1` from a local
unreviewed compiler release. Neither file has a trailing newline. Its
Ofuda identity is
`29641d135f99b3757308ab727410f95b71d30394bbe149ebc69286b97ff84f0f`.
The evidence identity is
`844d3310aafd89751cd1b5d014336b9efd1e05d6aa6d86f6d9d1fcdc2a624f83`.
These pins describe the test fixture. They give no authority to a new
source checkout or release.

Run from the repository root with built tools.

```sh
sh toolchain/sliced-focus-test.sh target/toolchain/makoto-seed
sh toolchain/derive-test.sh target/toolchain/makoto-derive
```

The first test authenticates the archived goal and checks the canonical
`makoto-linear/4` envelope. The original singleton path rejects these
weights. Opting in with `makoto-derive replay-sliced` selects the independent
`makoto-sliced-focus/1` extension. This mode runs the same source checks and
reports its extra arithmetic replays separately. The production receipt
format stays unchanged.

The extension keeps the strictly smaller connected component and requires
an independent ordered proof. It handles scalar aliases, an implication
with a variable-to-zero conclusion, one byte-range universal and one
surviving observed read. It introduces both universal instances and tracks
the three reads in occurrence order, including implications for equal
indices and the zero value of out-of-range reads. The independently
generated graph must expand to a single branch with multiple rows. Every
weight is checked against that branch by the unchanged arithmetic kernel.
The extension does not model the full production search or every case of
its Focused transformation. Other envelope-only counts remain separate.

For this fixture the ordinary production selector produces one matrix
with 51 rows and 62 columns. In the portable matrix format the line starts
with the column count. Each cell follows as three numbers for sign, low
word and high word of its magnitude. Decimal fields are comma separated
and the final byte is LF. The regression pins the complete matrix,
including unused rows and zero columns, to the SHA-256 digest
`0406902133db0b91f47e09915fcf555b46e865921fc356980bdb25865a60c1f4`.
The nonzero weights at zero-based rows 41, 46 and 50 refute the joint
constraints `t2 ≤ length`, `length < limit` and `limit ≤ t2`.

Controls change each multiplier individually, test a valid rescaling,
alter the goal and binding, corrupt the wire syntax and exercise prepared
and unsupported forms. The second test also rebuilds all enclosing
digests for a changed function returning `y` under a contract requiring
a result less than `x + 1`. The inputs `x = 0`, `y = 1` falsify it.
