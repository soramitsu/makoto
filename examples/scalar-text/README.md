# A scalar UTF-8 validator with release proofs

The [source](src/main.mkt) walks one code point at a time. The native compiler
recognizes its executable operations and emits a vector path for long inputs
on supported CPUs. The source needs no intrinsics or scheduling annotations.

Run the following commands from this directory with a built Makoto toolchain.

```sh
../../target/makoto/bin/kamotsu build --release
../../target/makoto/bin/kamotsu verify target/release/scalar-text.ofuda target/release/scalar-text
target/release/scalar-text
```

The [proof scripts](proofs/main/accepts.proof) cover the 69 obligations generated
for this program. They establish safe accesses, arithmetic, termination and the
stated contracts. Successful validation implies a valid range. ASCII ranges
succeed. A nonempty accepted range starts with a legal leading byte, and a
one-byte range succeeds exactly for ASCII. The executable also checks a valid
four-byte code point and an invalid surrogate. Both examples are short enough
to take the scalar path. The [Makoto differential test](../norito/conformance/utf8.mkt)
checks longer inputs against an independent scalar decoder. Its
[launcher](../norito/conformance/utf8.py) exercises the vector path on supported
hosts and can also select the portable kernel or the Makoto library directly.

The [block model](../../formal/lean/Makoto/Utf8.lean) separately compares
scalar and vector decisions across block boundaries. The bootstrap compiler,
native code generation and hardware remain trusted. The example covers this
standalone program. The [Norito package](../norito/README.md) uses a separate
library validator and has its own verification obligations.
