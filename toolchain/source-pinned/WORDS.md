# Word results for language 0.2

The standalone getrandom package comes from revision
`6cb3e6c941fb037c7da500d661e964dda48efb11` in `libraries/sources.toml`
with the development patch `libraries/patches/getrandom-6cb3e6c9-port.patch`
from the standalone kit. The Apache license accompanies the source.

`makoto-source-model/4 archive-coverage-v168` checks the same three
digests and exact count as the other model profiles. The source must
have a manifest granting random access, no dependencies and an explicit
`uses rand` effect. The host operation is an unqualified, unshadowed
`os_random` with a mutable byte-slice parameter and a direct, unmodified
local binding of its length. The model constrains the returned status,
the byte ranges and the slice update. It makes no claim about the
distribution, independence or unpredictability of any bytes.

This profile renders `Result<u32, i64>` and `Result<u64, i64>`, ordered
`Ok` and `Err` arms in contracts, and statement matches on a local.
It retains the v166 proof methods and adds method 210. Source selections
serialize it as 310 to keep the original supplemental method 210 distinct.
The checker requires both complete inductive types with their canonical
tags and payload projections. For decoding, it follows the original
branch test and each unconditional index, lookup, cast, scale and addition
equation. It compares the resulting little-endian sum against the claimed
payload. For concrete success assertions it separately recomputes the
word from the literal list with checked integer arithmetic. For error
results it checks the exact status or the negative interval, as requested
by the statement. Closed examples check the active constructor and
payload. The rule requires the supported binder and hypothesis layouts,
at most 128 hypotheses and at most 32,768 statement bytes. Unsupported
cases remain open.

The negative pin corresponds to a changed low bit of a decoded word.
The regression rebinds the source digest and all three changed goals,
including the two subsequent assertions with an altered premise.

~~~sh
PATH=/usr/bin:/bin sh toolchain/source-model-v4-test.sh "$BIN/makoto-derive" "$BIN/makoto-package" full
~~~
