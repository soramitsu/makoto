# Generate P-256 field arithmetic

The [Makoto generator](src/main.mkt) writes the unrolled Montgomery
arithmetic, the table of base point multiples and the two inversion chains
in [`p256.mkt`](../../p256/src/p256.mkt). It reads that source on standard
input and writes it back with the four generated regions replaced. A source
with missing, repeated or reordered regions produces no output.

Run these commands from the repository root with the
[self-hosted tools](../../../toolchain/README.md#start-without-rust) and a
writable scratch directory in `WORK`.

```sh
src=libraries/generators/p256
target/toolchain/makoto-package build "$src" > "$WORK/p256.c"
cc -std=c11 -O1 "$WORK/p256.c" -o "$WORK/p256"
sh "$src/test.sh" "$WORK/p256" libraries/p256
"$WORK/p256" < libraries/p256/src/p256.mkt > "$WORK/p256.mkt"
```

The table comes from affine additions over plain modular arithmetic, one bit
at a time. Every point must satisfy the curve equation. Each inversion chain
is replayed on exponents and must compute exactly p − 2 or n − 2. The test
restores blanked and damaged regions and compares them with the digest of
the retired Python generator's output. The [conformance suite](../../p256/conformance)
checks the arithmetic itself against an independent model and OpenSSL.
